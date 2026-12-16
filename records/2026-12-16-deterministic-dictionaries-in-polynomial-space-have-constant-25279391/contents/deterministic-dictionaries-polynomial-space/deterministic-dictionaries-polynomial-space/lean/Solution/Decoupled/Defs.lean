import Solution.CleanState
import Solution.CacheStruct

/-!
# Decoupled `(u, bCell, S, M_ram)` External-Memory / Cell-Probe Model and Clean-State Reduction

Decouples the four architectural parameters completely:
- `u : ℕ` — key bit-length (universe `Fin (2 ^ u)` of size `2 ^ u`),
- `bCell : ℕ` — external cell / disk-block bit-width (`Mem bCell S := Fin S → Fin (2 ^ bCell)`),
- `S : ℕ` — external cell / disk-block count,
- `M_ram : ℕ` — free mutable internal-memory bit-capacity (`Fin (2 ^ M_ram)`).

Reuses `Op`, `applyOp`, `IsValidSeq`, `IsDeleteFreeDistinct`, `Mem`, `zeroMem`, `updateMem`,
`ROTree`, `hammingDist`, `Batch`, `IsValidBatchSeq`, `seqSetState`, `totalOps`, and `applyOps`
directly from `CellProbeMembership.Internal`.
-/

namespace CellProbeMembership.Decoupled

open CellProbeMembership.Internal

/-! ## 1. External-Memory / Decoupled Cell-Probe Model with Free Mutable Internal RAM -/

/-- Adaptive deterministic decision tree over `S` external `bCell`-bit cells/blocks with
arbitrary free transitions of an `M_ram`-bit internal memory at halting leaves. -/
inductive IOTree (bCell S M_ram : ℕ) where
  | halt (y : Bool) (c' : Fin (2 ^ M_ram))
  | read (a : Fin S) (next : Fin (2 ^ bCell) → IOTree bCell S M_ram)
  | write (a : Fin S) (v : Fin (2 ^ bCell)) (next : IOTree bCell S M_ram)

/-- Execute an `IOTree` from external memory `M`, returning `(M', c', y, externalIOs)`. -/
def execIOTree {bCell S M_ram : ℕ} (M : Mem bCell S) :
    IOTree bCell S M_ram → Mem bCell S × Fin (2 ^ M_ram) × Bool × ℕ
  | .halt y c' => (M, c', y, 0)
  | .read a next =>
      let res := execIOTree M (next (M a))
      (res.1, res.2.1, res.2.2.1, res.2.2.2 + 1)
  | .write a v next =>
      let res := execIOTree (updateMem M a v) next
      (res.1, res.2.1, res.2.2.1, res.2.2.2 + 1)

/-- Deterministic `(u, bCell, S, M_ram)` external-memory / decoupled cell-probe membership
structure: for every internal RAM state `c ∈ Fin (2 ^ M_ram)` and operation `σ : Op u`,
assigns an adaptive external-memory decision tree `tree c σ`. -/
structure IOMembershipStructure (u bCell S M_ram : ℕ) where
  tree : Fin (2 ^ M_ram) → Op u → IOTree bCell S M_ram

/-- Sequentially execute an operation list from `(M, c, X)`, returning
`(M_final, c_final, X_final, allLookupsCorrect, totalExternalIOs)`. -/
def execIOSeqFrom {u bCell S M_ram : ℕ} (D : IOMembershipStructure u bCell S M_ram)
    (M : Mem bCell S) (c : Fin (2 ^ M_ram)) (X : Finset (Fin (2 ^ u))) :
    List (Op u) → Mem bCell S × Fin (2 ^ M_ram) × Finset (Fin (2 ^ u)) × Bool × ℕ
  | [] => (M, c, X, true, 0)
  | σ :: rest =>
      let r1 := execIOTree M (D.tree c σ)
      let stepOk : Bool :=
        match σ with
        | .lookup x => (r1.2.2.1 == decide (x ∈ X))
        | _ => true
      let r2 := execIOSeqFrom D r1.1 r1.2.1 (applyOp X σ) rest
      (r2.1, r2.2.1, r2.2.2.1, stepOk && r2.2.2.2.1, r1.2.2.2 + r2.2.2.2.2)

/-- Cumulative external block changes (sum of step-by-step disk Hamming distances) along `seq`. -/
def ioCellChangesFrom {u bCell S M_ram : ℕ} (D : IOMembershipStructure u bCell S M_ram)
    (M : Mem bCell S) (c : Fin (2 ^ M_ram)) : List (Op u) → ℕ
  | [] => 0
  | σ :: rest =>
      let r1 := execIOTree M (D.tree c σ)
      Internal.hammingDist M r1.1 + ioCellChangesFrom D r1.1 r1.2.1 rest

/-- `D` is `δ`-valid for set `X` on joint state `(M, c)`: zero false negatives on `X`,
and at most `δ * 2 ^ u` false positives outside `X`. -/
def IsIODeltaValid {u bCell S M_ram : ℕ} (D : IOMembershipStructure u bCell S M_ram)
    (δ : ℝ) (M : Mem bCell S) (c : Fin (2 ^ M_ram)) (X : Finset (Fin (2 ^ u))) : Prop :=
  (∀ x ∈ X, (execIOTree M (D.tree c (.lookup x))).2.2.1 = true) ∧
  (((Finset.univ.filter fun x : Fin (2 ^ u) =>
      x ∉ X ∧ (execIOTree M (D.tree c (.lookup x))).2.2.1 = true).card : ℝ) ≤ δ * (2 : ℝ) ^ u)

/-- `D` maintains `δ`-AMQ validity at every prefix of `seq` starting from `(M, c, X)`. -/
def allStepsIODeltaValidFrom {u bCell S M_ram : ℕ} (D : IOMembershipStructure u bCell S M_ram)
    (δ : ℝ) (M : Mem bCell S) (c : Fin (2 ^ M_ram)) (X : Finset (Fin (2 ^ u))) :
    List (Op u) → Prop
  | [] => IsIODeltaValid D δ M c X
  | σ :: rest =>
      let r1 := execIOTree M (D.tree c σ)
      IsIODeltaValid D δ M c X ∧ allStepsIODeltaValidFrom D δ r1.1 r1.2.1 (applyOp X σ) rest

/-- `D` maintains `δ`-AMQ validity at every step of `seq` from `(M_init, c_init)` within
asymmetric amortized external I/O cost `(tu, tq)`. -/
def CorrectlyExecutesIODeltaAMQAsymmetricFrom {u bCell S M_ram : ℕ}
    (D : IOMembershipStructure u bCell S M_ram) (M_init : Mem bCell S) (c_init : Fin (2 ^ M_ram))
    (δ : ℝ) (seq : List (Op u)) (tu tq : ℝ) : Prop :=
  let res := execIOSeqFrom D M_init c_init ∅ seq
  allStepsIODeltaValidFrom D δ M_init c_init ∅ seq ∧
    (res.2.2.2.2 : ℝ) ≤ tu * (numInserts seq : ℝ) + tq * (numLookups seq : ℝ)

/-- `D` maintains `δ`-AMQ validity at every step of `seq` from `(M_init, c_init)` within
symmetric amortized external I/O cost `T`. -/
def CorrectlyExecutesIODeltaAMQWithinAmortizedFrom {u bCell S M_ram : ℕ}
    (D : IOMembershipStructure u bCell S M_ram) (M_init : Mem bCell S) (c_init : Fin (2 ^ M_ram))
    (δ : ℝ) (seq : List (Op u)) (T : ℝ) : Prop :=
  let res := execIOSeqFrom D M_init c_init ∅ seq
  allStepsIODeltaValidFrom D δ M_init c_init ∅ seq ∧
    (res.2.2.2.2 : ℝ) ≤ T * (seq.length : ℝ)

/-- `(D, M_init, c_init)` is `(d, δ, maxChanges)`-good on insertion sequence `ks`: at every
prefix `t ≤ ks.length`, the post-insert state `(M_t, c_t)` is `δ`-valid for `(ks.take t).toFinset`,
every lookup `x ∈ Fin (2 ^ u)` on `(M_t, c_t)` uses at most `d` external I/Os, and cumulative
external block changes along `ks` are at most `maxChanges`. -/
def IsIOGoodOnInserts {u bCell S M_ram : ℕ}
    (D : IOMembershipStructure u bCell S M_ram) (M_init : Mem bCell S) (c_init : Fin (2 ^ M_ram))
    (d : ℕ) (δ : ℝ) (maxChanges : ℕ) (ks : List (Fin (2 ^ u))) : Prop :=
  (∀ t : ℕ, t ≤ ks.length →
    let res := execIOSeqFrom D M_init c_init ∅ ((ks.take t).map Op.insert)
    IsIODeltaValid D δ res.1 res.2.1 (ks.take t).toFinset ∧
    ∀ x : Fin (2 ^ u), (execIOTree res.1 (D.tree res.2.1 (.lookup x))).2.2.2 ≤ d) ∧
  ioCellChangesFrom D M_init c_init (ks.map Op.insert) ≤ maxChanges

/-! ## 2. Basic Execution, Hamming, and Read-Only Extraction Lemmas -/

theorem hammingDist_execIOTree_le_probes {bCell S M_ram : ℕ} (M : Mem bCell S)
    (t : IOTree bCell S M_ram) :
    Internal.hammingDist M (execIOTree M t).1 ≤ (execIOTree M t).2.2.2 := by
  induction t generalizing M with
  | halt y c' => simp [execIOTree]
  | read a next ih =>
      simp only [execIOTree]
      exact le_trans (ih (M a) M) (Nat.le_succ _)
  | write a v next ih =>
      simp only [execIOTree]
      have h1 := hammingDist_updateMem_le M a v
      have h2 := ih (updateMem M a v)
      have htri := Internal.hammingDist_triangle M (updateMem M a v) (execIOTree (updateMem M a v) next).1
      omega

theorem hammingDist_execIOSeqFrom_le_probes {u bCell S M_ram : ℕ}
    (D : IOMembershipStructure u bCell S M_ram) (M : Mem bCell S) (c : Fin (2 ^ M_ram))
    (X : Finset (Fin (2 ^ u))) (seq : List (Op u)) :
    Internal.hammingDist M (execIOSeqFrom D M c X seq).1 ≤ (execIOSeqFrom D M c X seq).2.2.2.2 := by
  induction seq generalizing M c X with
  | nil => simp [execIOSeqFrom]
  | cons σ rest ih =>
      simp only [execIOSeqFrom]
      have h1 := hammingDist_execIOTree_le_probes M (D.tree c σ)
      have h2 := ih (execIOTree M (D.tree c σ)).1 (execIOTree M (D.tree c σ)).2.1 (applyOp X σ)
      have htri := Internal.hammingDist_triangle M (execIOTree M (D.tree c σ)).1
        (execIOSeqFrom D (execIOTree M (D.tree c σ)).1 (execIOTree M (D.tree c σ)).2.1
          (applyOp X σ) rest).1
      omega

theorem hammingDist_execIOSeqFrom_le_cellChanges {u bCell S M_ram : ℕ}
    (D : IOMembershipStructure u bCell S M_ram) (M : Mem bCell S) (c : Fin (2 ^ M_ram))
    (X : Finset (Fin (2 ^ u))) (seq : List (Op u)) :
    Internal.hammingDist M (execIOSeqFrom D M c X seq).1 ≤ ioCellChangesFrom D M c seq := by
  induction seq generalizing M c X with
  | nil => simp [execIOSeqFrom, ioCellChangesFrom]
  | cons σ rest ih =>
      simp only [execIOSeqFrom, ioCellChangesFrom]
      have h2 := ih (execIOTree M (D.tree c σ)).1 (execIOTree M (D.tree c σ)).2.1 (applyOp X σ)
      have htri := Internal.hammingDist_triangle M (execIOTree M (D.tree c σ)).1
        (execIOSeqFrom D (execIOTree M (D.tree c σ)).1 (execIOTree M (D.tree c σ)).2.1
          (applyOp X σ) rest).1
      omega

theorem execIOSeqFrom_append {u bCell S M_ram : ℕ}
    (D : IOMembershipStructure u bCell S M_ram) (M : Mem bCell S) (c : Fin (2 ^ M_ram))
    (X : Finset (Fin (2 ^ u))) (seq₁ seq₂ : List (Op u)) :
    execIOSeqFrom D M c X (seq₁ ++ seq₂) =
      let r1 := execIOSeqFrom D M c X seq₁
      let r2 := execIOSeqFrom D r1.1 r1.2.1 r1.2.2.1 seq₂
      (r2.1, r2.2.1, r2.2.2.1, r1.2.2.2.1 && r2.2.2.2.1, r1.2.2.2.2 + r2.2.2.2.2) := by
  induction seq₁ generalizing M c X with
  | nil => simp [execIOSeqFrom]
  | cons σ rest ih =>
      simp only [List.cons_append, execIOSeqFrom, ih, Bool.and_assoc, Nat.add_assoc]

theorem ioCellChangesFrom_append {u bCell S M_ram : ℕ}
    (D : IOMembershipStructure u bCell S M_ram) (M : Mem bCell S) (c : Fin (2 ^ M_ram))
    (seq₁ seq₂ : List (Op u)) :
    ioCellChangesFrom D M c (seq₁ ++ seq₂) =
      ioCellChangesFrom D M c seq₁ +
        ioCellChangesFrom D (execIOSeqFrom D M c ∅ seq₁).1 (execIOSeqFrom D M c ∅ seq₁).2.1 seq₂ := by
  induction seq₁ generalizing M c with
  | nil => simp [ioCellChangesFrom, execIOSeqFrom]
  | cons σ rest ih =>
      simp only [List.cons_append, ioCellChangesFrom, execIOSeqFrom]
      have hmem : ∀ X₁ X₂,
          (execIOSeqFrom D (execIOTree M (D.tree c σ)).1 (execIOTree M (D.tree c σ)).2.1 X₁ rest).1 =
          (execIOSeqFrom D (execIOTree M (D.tree c σ)).1 (execIOTree M (D.tree c σ)).2.1 X₂ rest).1 ∧
          (execIOSeqFrom D (execIOTree M (D.tree c σ)).1 (execIOTree M (D.tree c σ)).2.1 X₁ rest).2.1 =
          (execIOSeqFrom D (execIOTree M (D.tree c σ)).1 (execIOTree M (D.tree c σ)).2.1 X₂ rest).2.1 := by
        intro X₁ X₂
        clear ih
        generalize (execIOTree M (D.tree c σ)).1 = M'
        generalize (execIOTree M (D.tree c σ)).2.1 = c'
        induction rest generalizing M' c' X₁ X₂ with
        | nil => exact ⟨rfl, rfl⟩
        | cons τ tl iht => exact iht _ _ _ _
      rw [ih (execIOTree M (D.tree c σ)).1 (execIOTree M (D.tree c σ)).2.1]
      have hm := hmem ∅ (applyOp ∅ σ)
      rw [hm.1, hm.2, Nat.add_assoc]

theorem execIOSeqFrom_setState {u bCell S M_ram : ℕ}
    (D : IOMembershipStructure u bCell S M_ram) (M : Mem bCell S) (c : Fin (2 ^ M_ram))
    (X : Finset (Fin (2 ^ u))) (seq : List (Op u)) :
    (execIOSeqFrom D M c X seq).2.2.1 = applyOps X seq := by
  induction seq generalizing M c X with
  | nil => rfl
  | cons σ rest ih => exact ih _ _ (applyOp X σ)

theorem execIOSeqFrom_state_indep {u bCell S M_ram : ℕ}
    (D : IOMembershipStructure u bCell S M_ram) (M : Mem bCell S) (c : Fin (2 ^ M_ram))
    (X₁ X₂ : Finset (Fin (2 ^ u))) (seq : List (Op u)) :
    (execIOSeqFrom D M c X₁ seq).1 = (execIOSeqFrom D M c X₂ seq).1 ∧
    (execIOSeqFrom D M c X₁ seq).2.1 = (execIOSeqFrom D M c X₂ seq).2.1 ∧
    (execIOSeqFrom D M c X₁ seq).2.2.2.2 = (execIOSeqFrom D M c X₂ seq).2.2.2.2 := by
  induction seq generalizing M c X₁ X₂ with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons σ rest ih =>
      obtain ⟨h1, h2, h3⟩ := ih _ _ (applyOp X₁ σ) (applyOp X₂ σ)
      exact ⟨h1, h2, by simp only [execIOSeqFrom]; rw [h3]⟩

theorem allStepsIODeltaValidFrom_append {u bCell S M_ram : ℕ}
    (D : IOMembershipStructure u bCell S M_ram) (δ : ℝ) (M : Mem bCell S) (c : Fin (2 ^ M_ram))
    (X : Finset (Fin (2 ^ u))) (seq₁ seq₂ : List (Op u))
    (h : allStepsIODeltaValidFrom D δ M c X (seq₁ ++ seq₂)) :
    allStepsIODeltaValidFrom D δ (execIOSeqFrom D M c X seq₁).1
      (execIOSeqFrom D M c X seq₁).2.1 (applyOps X seq₁) seq₂ := by
  induction seq₁ generalizing M c X with
  | nil => simpa [execIOSeqFrom, applyOps] using h
  | cons σ rest ih =>
      simp only [List.cons_append, allStepsIODeltaValidFrom, execIOSeqFrom, applyOps] at h ⊢
      exact ih _ _ (applyOp X σ) h.2

theorem allStepsIODeltaValidFrom_head {u bCell S M_ram : ℕ}
    (D : IOMembershipStructure u bCell S M_ram) (δ : ℝ) (M : Mem bCell S) (c : Fin (2 ^ M_ram))
    (X : Finset (Fin (2 ^ u))) (seq : List (Op u))
    (h : allStepsIODeltaValidFrom D δ M c X seq) :
    IsIODeltaValid D δ M c X := by
  cases seq with
  | nil => exact h
  | cons _ _ => exact h.1

/-- Recursive builder extracting a depth-`≤ L` read-only tree over `Mem bCell S` from an `IOTree`. -/
def buildIOROTree {bCell S M_ram : ℕ} :
    ℕ → (Fin S → Option (Fin (2 ^ bCell))) → IOTree bCell S M_ram → ROTree bCell S
  | 0, _, .halt y _ => .halt y
  | 0, _, _ => .halt false
  | _ + 1, _, .halt y _ => .halt y
  | L + 1, μ, .write a v next =>
      buildIOROTree L (fun a' => if a' = a then some v else μ a') next
  | L + 1, μ, .read a next =>
      match μ a with
      | some v => buildIOROTree L μ (next v)
      | none =>
          .read a (fun v =>
            buildIOROTree L (fun a' => if a' = a then some v else μ a') (next v))

/-- Extract a depth-`≤ L` read-only decision tree from an `IOTree`. -/
def extractIOROTree {bCell S M_ram : ℕ} (L : ℕ) (t : IOTree bCell S M_ram) : ROTree bCell S :=
  buildIOROTree L (fun _ => none) t

theorem buildIOROTree_depth_le {bCell S M_ram : ℕ} (L : ℕ)
    (μ : Fin S → Option (Fin (2 ^ bCell))) (t : IOTree bCell S M_ram) :
    (buildIOROTree L μ t).depth ≤ L := by
  induction L generalizing μ t with
  | zero => cases t <;> simp [buildIOROTree]
  | succ L ih =>
      cases t with
      | halt y _ => simp [buildIOROTree]
      | write a v next => exact le_trans (ih _ next) (Nat.le_succ L)
      | read a next =>
          simp only [buildIOROTree]
          cases hμ : μ a with
          | some v => exact le_trans (ih μ (next v)) (Nat.le_succ L)
          | none =>
              rw [ROTree.depth_read_le_iff]
              intro v
              exact ih _ (next v)

theorem extractIOROTree_depth_le {bCell S M_ram : ℕ} (L : ℕ) (t : IOTree bCell S M_ram) :
    (extractIOROTree L t).depth ≤ L :=
  buildIOROTree_depth_le L (fun _ => none) t

private theorem buildIOROTree_eval_of_probes_le {bCell S M_ram : ℕ} (L : ℕ)
    (M Mcur : Mem bCell S) (μ : Fin S → Option (Fin (2 ^ bCell))) (t : IOTree bCell S M_ram)
    (hmatch : ∀ a : Fin S, Mcur a = (μ a).getD (M a))
    (hp : (execIOTree Mcur t).2.2.2 ≤ L) :
    (buildIOROTree L μ t).eval M = (execIOTree Mcur t).2.2.1 := by
  induction L generalizing Mcur μ t with
  | zero =>
      cases t with
      | halt y _ => rfl
      | read a next => simp only [execIOTree] at hp; omega
      | write a v next => simp only [execIOTree] at hp; omega
  | succ L ih =>
      cases t with
      | halt y _ => rfl
      | write a v next =>
          simp only [execIOTree] at hp ⊢
          refine ih (updateMem Mcur a v) (fun a' => if a' = a then some v else μ a') next ?_
            (by omega)
          intro a'
          by_cases h : a' = a
          · subst h; simp [updateMem]
          · simp [updateMem, h, hmatch a']
      | read a next =>
          simp only [execIOTree] at hp ⊢
          have hp' : (execIOTree Mcur (next (Mcur a))).2.2.2 ≤ L := by omega
          simp only [buildIOROTree]
          cases hμ : μ a with
          | some v =>
              have hMa : Mcur a = v := by simpa [hμ] using hmatch a
              rw [hMa] at hp' ⊢
              exact ih Mcur μ (next v) hmatch hp'
          | none =>
              have hMa : Mcur a = M a := by simpa [hμ] using hmatch a
              simp only [ROTree.eval_read]
              rw [hMa] at hp' ⊢
              refine ih Mcur (fun a' => if a' = a then some (M a) else μ a') (next (M a)) ?_ hp'
              intro a'
              by_cases h : a' = a
              · subst h; simpa using hMa
              · simp [h, hmatch a']

theorem extractIOROTree_eval_of_probes_le {bCell S M_ram : ℕ} (L : ℕ)
    (M : Mem bCell S) (t : IOTree bCell S M_ram)
    (hp : (execIOTree M t).2.2.2 ≤ L) :
    (extractIOROTree L t).eval M = (execIOTree M t).2.2.1 :=
  buildIOROTree_eval_of_probes_le L M M (fun _ => none) t (fun _ => rfl) hp

/-! ## 3. Exact Space Embedding (`S ≤ S'`) -/

/-- Restrict external memory of `S'` cells to its first `S` cells (`S ≤ S'`). -/
def restrictIOMem {bCell S S' : ℕ} (hS : S ≤ S') (M : Mem bCell S') : Mem bCell S :=
  fun a => M (Fin.castLE hS a)

/-- Pad external memory of `S` cells to `S'` cells with zeros (`S ≤ S'`). -/
def padIOMem {bCell S S' : ℕ} (_hS : S ≤ S') (M : Mem bCell S) : Mem bCell S' :=
  fun a => if h : a.val < S then M ⟨a.val, h⟩ else 0

theorem restrictIOMem_padIOMem {bCell S S' : ℕ} (hS : S ≤ S') (M : Mem bCell S) :
    restrictIOMem hS (padIOMem hS M) = M := by
  funext a
  simp [restrictIOMem, padIOMem, a.isLt]

theorem restrictIOMem_updateMem {bCell S S' : ℕ} (hS : S ≤ S') (M : Mem bCell S')
    (a : Fin S) (v : Fin (2 ^ bCell)) :
    restrictIOMem hS (updateMem M (Fin.castLE hS a) v) = updateMem (restrictIOMem hS M) a v := by
  funext a'
  simp only [restrictIOMem, updateMem]
  have hiff : Fin.castLE hS a' = Fin.castLE hS a ↔ a' = a :=
    ⟨fun h => Fin.ext (by simpa using congrArg Fin.val h), fun h => by rw [h]⟩
  by_cases h : a' = a
  · simp [h]
  · have h' : Fin.castLE hS a' ≠ Fin.castLE hS a := fun hc => h (hiff.mp hc)
    simp [h, h']

/-- Embed an `IOTree` over `S` cells into `S'` cells (`S ≤ S'`). -/
def embedIOTree {bCell S S' M_ram : ℕ} (hS : S ≤ S') :
    IOTree bCell S M_ram → IOTree bCell S' M_ram
  | .halt y c' => .halt y c'
  | .read a next => .read (Fin.castLE hS a) (fun v => embedIOTree hS (next v))
  | .write a v next => .write (Fin.castLE hS a) v (embedIOTree hS next)

theorem execIOTree_embedIOTree {bCell S S' M_ram : ℕ} (hS : S ≤ S')
    (M : Mem bCell S') (t : IOTree bCell S M_ram) :
    restrictIOMem hS (execIOTree M (embedIOTree hS t)).1 =
      (execIOTree (restrictIOMem hS M) t).1 ∧
    (∀ a : Fin S', S ≤ a.val → (execIOTree M (embedIOTree hS t)).1 a = M a) ∧
    (execIOTree M (embedIOTree hS t)).2 = (execIOTree (restrictIOMem hS M) t).2 := by
  induction t generalizing M with
  | halt y c' => exact ⟨rfl, fun _ _ => rfl, rfl⟩
  | read a next ih =>
      obtain ⟨h1, h2, h3⟩ := ih (M (Fin.castLE hS a)) M
      refine ⟨h1, h2, ?_⟩
      dsimp only [embedIOTree, execIOTree, restrictIOMem] at h3 ⊢
      rw [congrArg Prod.fst h3, congrArg (fun p => p.2.1) h3, congrArg (fun p => p.2.2) h3]
  | write a v next ih =>
      obtain ⟨h1, h2, h3⟩ := ih (updateMem M (Fin.castLE hS a) v)
      rw [restrictIOMem_updateMem] at h1 h3
      refine ⟨h1, ?_, ?_⟩
      · intro a' ha'
        dsimp only [embedIOTree, execIOTree]
        rw [h2 a' ha']
        have hne : a' ≠ Fin.castLE hS a := by
          intro heq
          have : a'.val = a.val := congrArg Fin.val heq
          omega
        simp [updateMem, hne]
      · dsimp only [embedIOTree, execIOTree] at h3 ⊢
        rw [congrArg Prod.fst h3, congrArg (fun p => p.2.1) h3, congrArg (fun p => p.2.2) h3]

theorem hammingDist_embed_eq {bCell S S' : ℕ} (hS : S ≤ S') (M₁ M₂ : Mem bCell S')
    (hhi : ∀ a : Fin S', S ≤ a.val → M₂ a = M₁ a) :
    Internal.hammingDist M₁ M₂ = Internal.hammingDist (restrictIOMem hS M₁) (restrictIOMem hS M₂) := by
  unfold Internal.hammingDist
  refine Finset.card_bij (fun a ha => ⟨a.val, by
      have hne : M₁ a ≠ M₂ a := (Finset.mem_filter.mp ha).2
      by_contra hlt
      exact hne (hhi a (by omega)).symm⟩) ?_ ?_ ?_
  · intro a ha
    have hne : M₁ a ≠ M₂ a := (Finset.mem_filter.mp ha).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    simpa [restrictIOMem] using hne
  · intro a₁ _ a₂ _ heq
    exact Fin.ext (by simpa using congrArg Fin.val heq)
  · intro b hb
    have hne : M₁ (Fin.castLE hS b) ≠ M₂ (Fin.castLE hS b) := (Finset.mem_filter.mp hb).2
    exact ⟨Fin.castLE hS b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩, Fin.ext rfl⟩

/-- Embed an `IOMembershipStructure` over `S` cells into `S'` cells (`S ≤ S'`). -/
def embedIOStructure {u bCell S S' M_ram : ℕ} (hS : S ≤ S')
    (D : IOMembershipStructure u bCell S M_ram) : IOMembershipStructure u bCell S' M_ram where
  tree := fun c σ => embedIOTree hS (D.tree c σ)

theorem execIOSeqFrom_embedIOStructure {u bCell S S' M_ram : ℕ} (hS : S ≤ S')
    (D : IOMembershipStructure u bCell S M_ram) (M : Mem bCell S') (c : Fin (2 ^ M_ram))
    (X : Finset (Fin (2 ^ u))) (seq : List (Op u)) :
    restrictIOMem hS (execIOSeqFrom (embedIOStructure hS D) M c X seq).1 =
      (execIOSeqFrom D (restrictIOMem hS M) c X seq).1 ∧
    (execIOSeqFrom (embedIOStructure hS D) M c X seq).2 =
      (execIOSeqFrom D (restrictIOMem hS M) c X seq).2 := by
  induction seq generalizing M c X with
  | nil => exact ⟨rfl, rfl⟩
  | cons σ rest ih =>
      have ht := execIOTree_embedIOTree hS M (D.tree c σ)
      have hc1 : (execIOTree M (embedIOTree hS (D.tree c σ))).2.1 =
          (execIOTree (restrictIOMem hS M) (D.tree c σ)).2.1 := congrArg Prod.fst ht.2.2
      have hy1 : (execIOTree M (embedIOTree hS (D.tree c σ))).2.2.1 =
          (execIOTree (restrictIOMem hS M) (D.tree c σ)).2.2.1 :=
        congrArg (fun p => p.2.1) ht.2.2
      have hp1 : (execIOTree M (embedIOTree hS (D.tree c σ))).2.2.2 =
          (execIOTree (restrictIOMem hS M) (D.tree c σ)).2.2.2 :=
        congrArg (fun p => p.2.2) ht.2.2
      obtain ⟨h1, h2⟩ := ih (execIOTree M (embedIOTree hS (D.tree c σ))).1
        (execIOTree M (embedIOTree hS (D.tree c σ))).2.1 (applyOp X σ)
      rw [ht.1, hc1] at h1 h2
      have htree : (embedIOStructure hS D).tree c σ = embedIOTree hS (D.tree c σ) := rfl
      refine ⟨?_, ?_⟩
      · simp only [execIOSeqFrom, htree]
        rw [hc1]
        exact h1
      · simp only [execIOSeqFrom, htree]
        rw [hc1, hy1, hp1, congrArg Prod.fst h2, congrArg (fun p => p.2.1) h2,
          congrArg (fun p => p.2.2.1) h2, congrArg (fun p => p.2.2.2) h2]

theorem ioCellChangesFrom_embedIOStructure {u bCell S S' M_ram : ℕ} (hS : S ≤ S')
    (D : IOMembershipStructure u bCell S M_ram) (M : Mem bCell S') (c : Fin (2 ^ M_ram))
    (seq : List (Op u)) :
    ioCellChangesFrom (embedIOStructure hS D) M c seq =
      ioCellChangesFrom D (restrictIOMem hS M) c seq := by
  induction seq generalizing M c with
  | nil => rfl
  | cons σ rest ih =>
      have ht := execIOTree_embedIOTree hS M (D.tree c σ)
      have hc1 : (execIOTree M (embedIOTree hS (D.tree c σ))).2.1 =
          (execIOTree (restrictIOMem hS M) (D.tree c σ)).2.1 := congrArg Prod.fst ht.2.2
      have htree : (embedIOStructure hS D).tree c σ = embedIOTree hS (D.tree c σ) := rfl
      simp only [ioCellChangesFrom, htree]
      rw [hammingDist_embed_eq hS M _ ht.2.1, ht.1, ih, ht.1, hc1]

theorem isIODeltaValid_embedIOStructure {u bCell S S' M_ram : ℕ} (hS : S ≤ S')
    (D : IOMembershipStructure u bCell S M_ram) (δ : ℝ) (M : Mem bCell S')
    (c : Fin (2 ^ M_ram)) (X : Finset (Fin (2 ^ u))) :
    IsIODeltaValid (embedIOStructure hS D) δ M c X ↔
      IsIODeltaValid D δ (restrictIOMem hS M) c X := by
  have hout : ∀ x : Fin (2 ^ u),
      (execIOTree M ((embedIOStructure hS D).tree c (.lookup x))).2.2.1 =
        (execIOTree (restrictIOMem hS M) (D.tree c (.lookup x))).2.2.1 :=
    fun x => congrArg (fun p => p.2.1) (execIOTree_embedIOTree hS M (D.tree c (.lookup x))).2.2
  simp only [IsIODeltaValid, hout]

theorem allStepsIODeltaValidFrom_embedIOStructure {u bCell S S' M_ram : ℕ} (hS : S ≤ S')
    (D : IOMembershipStructure u bCell S M_ram) (δ : ℝ) (M : Mem bCell S')
    (c : Fin (2 ^ M_ram)) (X : Finset (Fin (2 ^ u))) (seq : List (Op u)) :
    allStepsIODeltaValidFrom (embedIOStructure hS D) δ M c X seq ↔
      allStepsIODeltaValidFrom D δ (restrictIOMem hS M) c X seq := by
  induction seq generalizing M c X with
  | nil => exact isIODeltaValid_embedIOStructure hS D δ M c X
  | cons σ rest ih =>
      have ht := execIOTree_embedIOTree hS M (D.tree c σ)
      have hc1 : (execIOTree M (embedIOTree hS (D.tree c σ))).2.1 =
          (execIOTree (restrictIOMem hS M) (D.tree c σ)).2.1 := congrArg Prod.fst ht.2.2
      simp only [allStepsIODeltaValidFrom, embedIOStructure]
      rw [← embedIOStructure, isIODeltaValid_embedIOStructure hS D δ M c X, ih, ht.1, hc1]

theorem correctlyExecutesIODeltaAMQWithinAmortizedFrom_embedIOStructure
    {u bCell S S' M_ram : ℕ} (hS : S ≤ S') (D : IOMembershipStructure u bCell S M_ram)
    (M_init : Mem bCell S) (c_init : Fin (2 ^ M_ram)) (δ : ℝ) (seq : List (Op u)) (T : ℝ) :
    CorrectlyExecutesIODeltaAMQWithinAmortizedFrom (embedIOStructure hS D)
        (padIOMem hS M_init) c_init δ seq T ↔
      CorrectlyExecutesIODeltaAMQWithinAmortizedFrom D M_init c_init δ seq T := by
  have h1 := (execIOSeqFrom_embedIOStructure hS D (padIOMem hS M_init) c_init ∅ seq).2
  have h2 := allStepsIODeltaValidFrom_embedIOStructure hS D δ (padIOMem hS M_init) c_init ∅ seq
  rw [restrictIOMem_padIOMem] at h1 h2
  simp only [CorrectlyExecutesIODeltaAMQWithinAmortizedFrom, h1, h2]

theorem isIOGoodOnInserts_embedIOStructure {u bCell S S' M_ram : ℕ} (hS : S ≤ S')
    (D : IOMembershipStructure u bCell S M_ram) (M_init : Mem bCell S) (c_init : Fin (2 ^ M_ram))
    (d : ℕ) (δ : ℝ) (maxChanges : ℕ) (ks : List (Fin (2 ^ u))) :
    IsIOGoodOnInserts (embedIOStructure hS D) (padIOMem hS M_init) c_init d δ maxChanges ks ↔
      IsIOGoodOnInserts D M_init c_init d δ maxChanges ks := by
  have hcc := ioCellChangesFrom_embedIOStructure hS D (padIOMem hS M_init) c_init
    (ks.map Op.insert)
  rw [restrictIOMem_padIOMem] at hcc
  simp only [IsIOGoodOnInserts, hcc]
  refine and_congr ?_ Iff.rfl
  refine forall_congr' fun t => forall_congr' fun _ => ?_
  have hseq := execIOSeqFrom_embedIOStructure hS D (padIOMem hS M_init) c_init ∅
    ((ks.take t).map Op.insert)
  rw [restrictIOMem_padIOMem] at hseq
  have hcEq : (execIOSeqFrom (embedIOStructure hS D) (padIOMem hS M_init) c_init ∅
      ((ks.take t).map Op.insert)).2.1 =
      (execIOSeqFrom D M_init c_init ∅ ((ks.take t).map Op.insert)).2.1 :=
    congrArg Prod.fst hseq.2
  rw [isIODeltaValid_embedIOStructure, hseq.1, hcEq]
  refine and_congr Iff.rfl (forall_congr' fun x => ?_)
  have hlkp := (execIOTree_embedIOTree hS
    (execIOSeqFrom (embedIOStructure hS D) (padIOMem hS M_init) c_init ∅
      ((ks.take t).map Op.insert)).1
    (D.tree (execIOSeqFrom D M_init c_init ∅ ((ks.take t).map Op.insert)).2.1 (.lookup x))).2.2
  rw [hseq.1] at hlkp
  have hp : (execIOTree
      (execIOSeqFrom (embedIOStructure hS D) (padIOMem hS M_init) c_init ∅
        ((ks.take t).map Op.insert)).1
      ((embedIOStructure hS D).tree
        (execIOSeqFrom D M_init c_init ∅ ((ks.take t).map Op.insert)).2.1 (.lookup x))).2.2.2 =
      (execIOTree (execIOSeqFrom D M_init c_init ∅ ((ks.take t).map Op.insert)).1
        (D.tree (execIOSeqFrom D M_init c_init ∅ ((ks.take t).map Op.insert)).2.1
          (.lookup x))).2.2.2 :=
    congrArg (fun p => p.2.2) hlkp
  rw [hp]

/-! ## 4. Decoupled Cache-Determined `(L, B, ρ)`-Structures and Online Players -/

/-- Decoupled cache-determined `(L, B, ρ)`-structure on `U ⊆ Fin (2 ^ u)` over `Mem bCell S`,
with cache states indexed by `Fin numCache` (`0 < numCache ≤ 2 ^ B`). -/
structure DecCacheStruct (u bCell S L B : ℕ) (ρ : ℝ) (U : Finset (Fin (2 ^ u))) where
  numCache : ℕ
  hNumPos : 0 < numCache
  hNumLe : numCache ≤ 2 ^ B
  active : Fin numCache → Finset (Fin (2 ^ u))
  hActiveSub : ∀ v, active v ⊆ U
  hActiveCard : ∀ v, ρ * (U.card : ℝ) ≤ ((active v).card : ℝ)
  rtree : Fin numCache → Fin (2 ^ u) → ROTree bCell S
  hDepth : ∀ v x, x ∈ active v → (rtree v x).depth ≤ L

namespace DecCacheStruct

variable {u bCell S L B : ℕ} {ρ : ℝ} {U : Finset (Fin (2 ^ u))}

def IsRootReading (st : DecCacheStruct u bCell S L B ρ U) : Prop :=
  ∀ v x, x ∈ st.active v → (st.rtree v x).isRootReading

def a1 (st : DecCacheStruct u bCell S L B ρ U) (hS : 0 < S)
    (v : Fin st.numCache) (x : Fin (2 ^ u)) : Fin S :=
  (st.rtree v x).rootAddrOrZero hS

def padRoot (st : DecCacheStruct u bCell S L B ρ U) (hS : 0 < S) (hL : 1 ≤ L) :
    DecCacheStruct u bCell S L B ρ U where
  numCache := st.numCache
  hNumPos := st.hNumPos
  hNumLe := st.hNumLe
  active := st.active
  hActiveSub := st.hActiveSub
  hActiveCard := st.hActiveCard
  rtree v x := (st.rtree v x).padRoot hS
  hDepth v x hx := ROTree.padRoot_depth_le hS (st.rtree v x) hL (st.hDepth v x hx)

lemma padRoot_isRootReading (st : DecCacheStruct u bCell S L B ρ U) (hS : 0 < S) (hL : 1 ≤ L) :
    (st.padRoot hS hL).IsRootReading :=
  fun v x _ => ROTree.padRoot_isRootReading hS (st.rtree v x)

lemma padRoot_eval (st : DecCacheStruct u bCell S L B ρ U) (hS : 0 < S) (hL : 1 ≤ L)
    (v : Fin st.numCache) (x : Fin (2 ^ u)) (M : Mem bCell S) :
    ((st.padRoot hS hL).rtree v x).eval M = (st.rtree v x).eval M :=
  ROTree.padRoot_eval hS M (st.rtree v x)

def probeAgree (st : DecCacheStruct u bCell S L B ρ U) (hS : 0 < S)
    (v₁ v₂ : Fin st.numCache) : Finset (Fin (2 ^ u)) :=
  (st.active v₁ ∩ st.active v₂).filter (fun x => st.a1 hS v₁ x = st.a1 hS v₂ x)

lemma probeAgree_comm (st : DecCacheStruct u bCell S L B ρ U) (hS : 0 < S)
    (v₁ v₂ : Fin st.numCache) :
    st.probeAgree hS v₁ v₂ = st.probeAgree hS v₂ v₁ := by
  ext x; simp [probeAgree, and_comm, eq_comm]

lemma probeAgree_self (st : DecCacheStruct u bCell S L B ρ U) (hS : 0 < S)
    (v : Fin st.numCache) :
    st.probeAgree hS v v = st.active v := by
  ext x; simp [probeAgree]

def IsValidState (N : ℕ) (Λ : ℝ) (st : DecCacheStruct u bCell S L B ρ U)
    (X : Finset (Fin (2 ^ u))) (M : Mem bCell S) (v : Fin st.numCache) : Prop :=
  (∀ x ∈ X ∩ st.active v, (st.rtree v x).eval M = true) ∧
  (((st.active v).filter (fun x => (st.rtree v x).eval M = true)).card : ℝ) ≤ Λ * (N : ℝ)

lemma padRoot_isValidState_iff (st : DecCacheStruct u bCell S L B ρ U) (hS : 0 < S) (hL : 1 ≤ L)
    (N : ℕ) (Λ : ℝ) (X : Finset (Fin (2 ^ u))) (M : Mem bCell S) (v : Fin st.numCache) :
    (st.padRoot hS hL).IsValidState N Λ X M v ↔ st.IsValidState N Λ X M v := by
  simp [IsValidState, padRoot, ROTree.padRoot_eval]

lemma isValidState_of_subset (N : ℕ) (Λ : ℝ) (st : DecCacheStruct u bCell S L B ρ U)
    {X X' : Finset (Fin (2 ^ u))} (hsub : X ⊆ X') (M : Mem bCell S) (v : Fin st.numCache)
    (hv : st.IsValidState N Λ X' M v) :
    st.IsValidState N Λ X M v := by
  refine ⟨fun x hx => hv.1 x ?_, hv.2⟩
  exact Finset.mem_inter.mpr ⟨hsub (Finset.mem_inter.mp hx).1, (Finset.mem_inter.mp hx).2⟩

end DecCacheStruct

/-- Causal online deterministic batch player over a decoupled cache structure `st`. -/
structure DecOnlinePlayer {u bCell S L B : ℕ} {ρ : ℝ} {U : Finset (Fin (2 ^ u))}
    (st : DecCacheStruct u bCell S L B ρ U) (X_init : Finset (Fin (2 ^ u))) (N' : ℕ)
    (M_init : Mem bCell S) (v_init : Fin st.numCache) where
  step : List (Batch u) → Mem bCell S × Fin st.numCache × ℕ
  hStepDist : ∀ H : List (Batch u), IsValidBatchSeq U X_init N' H →
    ∀ i : ℕ, 1 ≤ i → i ≤ H.length →
      Internal.hammingDist (if i = 1 then M_init else (step (H.take (i - 1))).1)
        (step (H.take i)).1 ≤ (step (H.take i)).2.2

namespace DecOnlinePlayer

variable {u bCell S L B N' : ℕ} {ρ : ℝ} {U X_init : Finset (Fin (2 ^ u))}
  {st : DecCacheStruct u bCell S L B ρ U} {M_init : Mem bCell S} {v_init : Fin st.numCache}

def memOf (P : DecOnlinePlayer st X_init N' M_init v_init) (H : List (Batch u)) : Mem bCell S :=
  if H = [] then M_init else (P.step H).1

def cacheOf (P : DecOnlinePlayer st X_init N' M_init v_init)
    (H : List (Batch u)) : Fin st.numCache :=
  if H = [] then v_init else (P.step H).2.1

def totalCost (P : DecOnlinePlayer st X_init N' M_init v_init) (H : List (Batch u)) : ℕ :=
  ∑ i ∈ Finset.range H.length, (P.step (H.take (i + 1))).2.2

@[simp]
lemma totalCost_nil (P : DecOnlinePlayer st X_init N' M_init v_init) :
    P.totalCost [] = 0 := rfl

lemma totalCost_take_le (P : DecOnlinePlayer st X_init N' M_init v_init)
    (H : List (Batch u)) {k : ℕ} (hk : k ≤ H.length) :
    P.totalCost (H.take k) ≤ P.totalCost H := by
  unfold totalCost
  rw [List.length_take_of_le hk]
  have hsub : Finset.range k ⊆ Finset.range H.length := Finset.range_mono hk
  refine (Finset.sum_le_sum_of_subset hsub).trans_eq' ?_
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i + 1 ≤ k := Finset.mem_range.mp hi
  rw [List.take_take, Nat.min_eq_left hi']

lemma totalCost_snoc (P : DecOnlinePlayer st X_init N' M_init v_init)
    (H : List (Batch u)) (b : Batch u) :
    P.totalCost (H ++ [b]) = P.totalCost H + (P.step (H ++ [b])).2.2 := by
  unfold totalCost
  rw [List.length_append, List.length_singleton, Finset.sum_range_succ]
  congr 1
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i + 1 ≤ H.length := Finset.mem_range.mp hi
    rw [List.take_append_of_le_length hi']
  · have hlen : (H ++ [b]).length = H.length + 1 := by simp
    rw [← hlen, List.take_length]

lemma hammingDist_memOf_le_cost_diff (P : DecOnlinePlayer st X_init N' M_init v_init)
    {H : List (Batch u)} (hH : IsValidBatchSeqFrom U X_init H) (htot : totalOps H ≤ N')
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (hk₂ : k₂ ≤ H.length) :
    Internal.hammingDist (P.memOf (H.take k₁)) (P.memOf (H.take k₂)) ≤
      P.totalCost (H.take k₂) - P.totalCost (H.take k₁) := by
  induction k₂, hk using Nat.le_induction with
  | base => simp [Internal.hammingDist_self]
  | succ k hk ih =>
      have hk_le : k ≤ H.length := Nat.le_of_succ_le hk₂
      have hne : H ≠ [] := by intro h; subst h; simp at hk₂
      have hval : IsValidBatchSeq U X_init N' H := ⟨hne, htot, hH⟩
      have hstep := P.hStepDist H hval (k + 1) (Nat.succ_pos k) hk₂
      have hprev : P.memOf (H.take k) =
          if k + 1 = 1 then M_init else (P.step (H.take k)).1 := by
        cases k with
        | zero => simp [memOf]
        | succ m =>
            have hne' : H.take (m + 1) ≠ [] := by
              intro h; have := congrArg List.length h
              rw [List.length_take_of_le hk_le] at this; simp at this
            simp [memOf, hne']
      have hnext : P.memOf (H.take (k + 1)) = (P.step (H.take (k + 1))).1 := by
        have hne' : H.take (k + 1) ≠ [] := by
          intro h; have := congrArg List.length h
          rw [List.length_take_of_le hk₂] at this; simp at this
        simp [memOf, hne']
      have hstep' : Internal.hammingDist (P.memOf (H.take k)) (P.memOf (H.take (k + 1))) ≤
          (P.step (H.take (k + 1))).2.2 := by
        simpa [hprev, hnext] using hstep
      have hcost_succ : P.totalCost (H.take (k + 1)) =
          P.totalCost (H.take k) + (P.step (H.take (k + 1))).2.2 := by
        unfold totalCost
        rw [List.length_take_of_le hk₂, List.length_take_of_le hk_le, Finset.sum_range_succ]
        congr 1
        · refine Finset.sum_congr rfl fun i hi => ?_
          have hi' : i + 1 ≤ k := Finset.mem_range.mp hi
          rw [List.take_take, List.take_take, Nat.min_eq_left hi',
              Nat.min_eq_left (Nat.le_succ_of_le hi')]
        · rw [List.take_take, Nat.min_self]
      have hmono : P.totalCost (H.take k₁) ≤ P.totalCost (H.take k) := by
        have hlen_k : k₁ ≤ (H.take k).length := by rw [List.length_take_of_le hk_le]; exact hk
        have hle := P.totalCost_take_le (H.take k) hlen_k
        rwa [List.take_take, Nat.min_eq_left hk] at hle
      have htri := Internal.hammingDist_triangle (P.memOf (H.take k₁))
        (P.memOf (H.take k)) (P.memOf (H.take (k + 1)))
      have ih' := ih hk_le
      omega

end DecOnlinePlayer

/-! ## 5. Internal-RAM-Aware `CLEAN`-State Reduction for Amortized External I/O -/

/-- Build a full-universe `DecCacheStruct` of depth `L` and cache `M_ram` bits from `D`. -/
def mkIOCacheStruct {u bCell S M_ram : ℕ} (L : ℕ)
    (D : IOMembershipStructure u bCell S M_ram) :
    DecCacheStruct u bCell S L M_ram 1 Finset.univ where
  numCache := 2 ^ M_ram
  hNumPos := Nat.one_le_two_pow
  hNumLe := le_rfl
  active := fun _ => Finset.univ
  hActiveSub := fun _ => Finset.Subset.refl _
  hActiveCard := fun _ => by simp
  rtree := fun c x => extractIOROTree L (D.tree c (.lookup x))
  hDepth := fun c x _ => extractIOROTree_depth_le L (D.tree c (.lookup x))

private def findIOSlowKey {u bCell S M_ram : ℕ}
    (D : IOMembershipStructure u bCell S M_ram) (L : ℕ)
    (M : Mem bCell S) (c : Fin (2 ^ M_ram)) : Option (Fin (2 ^ u)) :=
  (List.finRange (2 ^ u)).find?
    (fun x => decide (L < (execIOTree M (D.tree c (.lookup x))).2.2.2))

private theorem findIOSlowKey_eq_none_iff {u bCell S M_ram : ℕ}
    (D : IOMembershipStructure u bCell S M_ram) (L : ℕ)
    (M : Mem bCell S) (c : Fin (2 ^ M_ram)) :
    findIOSlowKey D L M c = none ↔
      ∀ x : Fin (2 ^ u), (execIOTree M (D.tree c (.lookup x))).2.2.2 ≤ L := by
  simp [findIOSlowKey, List.find?_eq_none, List.mem_finRange]

private theorem findIOSlowKey_eq_some {u bCell S M_ram : ℕ}
    (D : IOMembershipStructure u bCell S M_ram) (L : ℕ)
    (M : Mem bCell S) (c : Fin (2 ^ M_ram)) {x : Fin (2 ^ u)}
    (h : findIOSlowKey D L M c = some x) :
    L < (execIOTree M (D.tree c (.lookup x))).2.2.2 := by
  unfold findIOSlowKey at h
  have hdec := List.find?_some h
  exact of_decide_eq_true hdec

/-- Execute slow lookups (`> L` external I/Os) from joint state `(M, c)` until `rem = 0` or
`(M, c)` is `L`-clean. Returns `(cleaningOps, finalMem, finalRAM, remainingBudget, cleaningIOs)`. -/
private def ioCleanLoop {u bCell S M_ram : ℕ}
    (D : IOMembershipStructure u bCell S M_ram) (L : ℕ) :
    ℕ → Mem bCell S → Fin (2 ^ M_ram) → List (Op u) × Mem bCell S × Fin (2 ^ M_ram) × ℕ × ℕ
  | 0, M, c => ([], M, c, 0, 0)
  | rem + 1, M, c =>
      match findIOSlowKey D L M c with
      | none => ([], M, c, rem + 1, 0)
      | some x =>
          let r1 := execIOTree M (D.tree c (.lookup x))
          let r2 := ioCleanLoop D L rem r1.1 r1.2.1
          (Op.lookup x :: r2.1, r2.2.1, r2.2.2.1, r2.2.2.2.1, r1.2.2.2 + r2.2.2.2.2)

private theorem ioCleanLoop_spec {u bCell S M_ram : ℕ}
    (D : IOMembershipStructure u bCell S M_ram) (L rem : ℕ)
    (M : Mem bCell S) (c : Fin (2 ^ M_ram)) (X : Finset (Fin (2 ^ u))) :
    let r := ioCleanLoop D L rem M c
    IsOnlyLookups r.1 ∧
    r.2.2.2.1 + r.1.length = rem ∧
    (execIOSeqFrom D M c X r.1).1 = r.2.1 ∧
    (execIOSeqFrom D M c X r.1).2.1 = r.2.2.1 ∧
    (execIOSeqFrom D M c X r.1).2.2.1 = X ∧
    (execIOSeqFrom D M c X r.1).2.2.2.2 = r.2.2.2.2 ∧
    (L + 1) * r.1.length ≤ r.2.2.2.2 ∧
    (0 < r.2.2.2.1 →
      ∀ x : Fin (2 ^ u), (execIOTree r.2.1 (D.tree r.2.2.1 (.lookup x))).2.2.2 ≤ L) := by
  induction rem generalizing M c with
  | zero => simp [ioCleanLoop, IsOnlyLookups, execIOSeqFrom]
  | succ rem ih =>
      simp only [ioCleanLoop]
      cases hfind : findIOSlowKey D L M c with
      | none =>
          refine ⟨trivial, by simp, rfl, rfl, rfl, rfl, by simp, fun _ =>
            (findIOSlowKey_eq_none_iff D L M c).mp hfind⟩
      | some x =>
          have hslow := findIOSlowKey_eq_some D L M c hfind
          have hrec := ih (execIOTree M (D.tree c (.lookup x))).1
            (execIOTree M (D.tree c (.lookup x))).2.1
          refine ⟨hrec.1, ?_, ?_, ?_, ?_, ?_, ?_, hrec.2.2.2.2.2.2.2⟩
          · simp only [List.length_cons]; have := hrec.2.1; omega
          · simpa [execIOSeqFrom, applyOp] using hrec.2.2.1
          · simpa [execIOSeqFrom, applyOp] using hrec.2.2.2.1
          · simpa [execIOSeqFrom, applyOp] using hrec.2.2.2.2.1
          · simp only [execIOSeqFrom, applyOp]; have := hrec.2.2.2.2.2.1; omega
          · simp only [List.length_cons, Nat.mul_succ]; have := hrec.2.2.2.2.2.2.1; omega

private def applyIOCleanBatch {u bCell S M_ram : ℕ}
    (D : IOMembershipStructure u bCell S M_ram) (L : ℕ)
    (M : Mem bCell S) (c : Fin (2 ^ M_ram)) (rem : ℕ) (b : Batch u) :
    List (Op u) × Mem bCell S × Fin (2 ^ M_ram) × ℕ × ℕ :=
  let bOps := batchOps b
  let rB := execIOSeqFrom D M c ∅ bOps
  let rC := ioCleanLoop D L rem rB.1 rB.2.1
  (bOps ++ rC.1, rC.2.1, rC.2.2.1, rC.2.2.2.1, rB.2.2.2.2 + rC.2.2.2.2)

private def runIOCleanAux {u bCell S M_ram : ℕ}
    (D : IOMembershipStructure u bCell S M_ram) (L : ℕ) :
    List (Op u) → Mem bCell S → Fin (2 ^ M_ram) → ℕ → ℕ → ℕ → List (Batch u) →
    List (Op u) × Mem bCell S × Fin (2 ^ M_ram) × ℕ × ℕ × ℕ
  | log, M, c, rem, tot, lastC, [] => (log, M, c, rem, tot, lastC)
  | log, M, c, rem, tot, _, b :: rest =>
      let r := applyIOCleanBatch D L M c rem b
      runIOCleanAux D L (log ++ r.1) r.2.1 r.2.2.1 r.2.2.2.1 (tot + r.2.2.2.2) r.2.2.2.2 rest

private def runIOClean {u bCell S M_ram : ℕ}
    (D : IOMembershipStructure u bCell S M_ram) (M_init : Mem bCell S) (c_init : Fin (2 ^ M_ram))
    (L N : ℕ) (H : List (Batch u)) :
    List (Op u) × Mem bCell S × Fin (2 ^ M_ram) × ℕ × ℕ × ℕ :=
  let r0 := ioCleanLoop D L N M_init c_init
  runIOCleanAux D L r0.1 r0.2.1 r0.2.2.1 r0.2.2.2.1 r0.2.2.2.2 0 H

private theorem runIOCleanAux_append {u bCell S M_ram : ℕ}
    (D : IOMembershipStructure u bCell S M_ram) (L : ℕ)
    (log : List (Op u)) (M : Mem bCell S) (c : Fin (2 ^ M_ram))
    (rem tot lastC : ℕ) (H₁ H₂ : List (Batch u)) :
    runIOCleanAux D L log M c rem tot lastC (H₁ ++ H₂) =
      let s := runIOCleanAux D L log M c rem tot lastC H₁
      runIOCleanAux D L s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2 H₂ := by
  induction H₁ generalizing log M c rem tot lastC with
  | nil => rfl
  | cons b rest ih => exact ih _ _ _ _ _ _

private theorem runIOClean_append_singleton {u bCell S M_ram : ℕ}
    (D : IOMembershipStructure u bCell S M_ram) (M_init : Mem bCell S) (c_init : Fin (2 ^ M_ram))
    (L N : ℕ) (H : List (Batch u)) (b : Batch u) :
    runIOClean D M_init c_init L N (H ++ [b]) =
      let s := runIOClean D M_init c_init L N H
      let r := applyIOCleanBatch D L s.2.1 s.2.2.1 s.2.2.2.1 b
      (s.1 ++ r.1, r.2.1, r.2.2.1, r.2.2.2.1, s.2.2.2.2.1 + r.2.2.2.2, r.2.2.2.2) := by
  simp only [runIOClean, runIOCleanAux_append, runIOCleanAux]

private theorem io_isOnlyLookups_replicate {u : ℕ} (k : ℕ) (x : Fin (2 ^ u)) :
    IsOnlyLookups (List.replicate k (Op.lookup x)) := by
  induction k with
  | zero => trivial
  | succ _ ih => exact ih

private theorem io_isDeleteFreeDistinctFrom_of_isOnlyLookups {u : ℕ}
    (X : Finset (Fin (2 ^ u))) (lkp : List (Op u)) (hl : IsOnlyLookups lkp) :
    IsDeleteFreeDistinctFrom X lkp := by
  induction lkp with
  | nil => trivial
  | cons σ rest ih => cases σ with
    | lookup _ => exact ih hl
    | insert _ => exact False.elim hl
    | delete _ => exact False.elim hl

private theorem io_isValidSeqFrom_of_isOnlyLookups {u : ℕ} (N : ℕ)
    (X : Finset (Fin (2 ^ u))) (lkp : List (Op u)) (hl : IsOnlyLookups lkp)
    (hX : X.card ≤ N) : IsValidSeqFrom N X lkp := by
  induction lkp with
  | nil => trivial
  | cons σ rest ih => cases σ with
    | lookup _ => exact ⟨hX, ih hl⟩
    | insert _ => exact False.elim hl
    | delete _ => exact False.elim hl

private theorem io_numInserts_of_isOnlyLookups {u : ℕ} (lkp : List (Op u))
    (hl : IsOnlyLookups lkp) : numInserts lkp = 0 := by
  induction lkp with
  | nil => rfl
  | cons σ rest ih => cases σ with
    | lookup _ => simpa [numInserts] using ih hl
    | insert _ => exact False.elim hl
    | delete _ => exact False.elim hl

private theorem io_numLookups_of_isOnlyLookups {u : ℕ} (lkp : List (Op u))
    (hl : IsOnlyLookups lkp) : numLookups lkp = lkp.length := by
  induction lkp with
  | nil => rfl
  | cons σ rest ih => cases σ with
    | lookup _ =>
        have h := ih hl
        simp only [numLookups, List.countP_cons, ↓reduceIte, List.length_cons] at h ⊢
        omega
    | insert _ => exact False.elim hl
    | delete _ => exact False.elim hl

private theorem io_numInserts_add_numLookups_of_deleteFree {u : ℕ}
    (X : Finset (Fin (2 ^ u))) (seq : List (Op u)) (hdf : IsDeleteFreeDistinctFrom X seq) :
    numInserts seq + numLookups seq = seq.length := by
  induction seq generalizing X with
  | nil => rfl
  | cons σ rest ih => cases σ with
    | lookup _ =>
        have h := ih X hdf
        simp only [numInserts, numLookups, List.countP_cons, Bool.false_eq_true, ↓reduceIte,
          List.length_cons] at h ⊢
        omega
    | insert x =>
        have h := ih (insert x X) hdf.2
        simp only [numInserts, numLookups, List.countP_cons, Bool.false_eq_true, ↓reduceIte,
          List.length_cons] at h ⊢
        omega
    | delete _ => exact False.elim hdf

private theorem io_applyOps_batchOps {u : ℕ} (X : Finset (Fin (2 ^ u))) (b : Batch u) :
    applyOps X (batchOps b) = applyBatch X b := by
  induction b generalizing X with
  | nil => simp [batchOps, applyBatch]
  | cons x rest ih =>
      simp only [batchOps, List.map_cons, applyOps_cons, applyOp]
      rw [← batchOps, ih (insert x X)]
      ext y; simp [applyBatch]

private theorem io_isDeleteFreeDistinctFrom_batchOps {u : ℕ} (X : Finset (Fin (2 ^ u)))
    (b : Batch u) (hnodup : b.Nodup) (hdisj : ∀ x ∈ b, x ∉ X) :
    IsDeleteFreeDistinctFrom X (batchOps b) := by
  induction b generalizing X with
  | nil => trivial
  | cons x rest ih =>
      rw [List.nodup_cons] at hnodup
      refine ⟨hdisj x List.mem_cons_self, ih (insert x X) hnodup.2 fun y hy => ?_⟩
      simp only [Finset.mem_insert, not_or]
      exact ⟨fun heq => hnodup.1 (heq ▸ hy), hdisj y (List.mem_cons_of_mem x hy)⟩

private theorem io_isValidSeqFrom_batchOps {u : ℕ} (N : ℕ) (X : Finset (Fin (2 ^ u)))
    (b : Batch u) (hcard : X.card + b.length ≤ N) :
    IsValidSeqFrom N X (batchOps b) := by
  induction b generalizing X with
  | nil => trivial
  | cons x rest ih =>
      have h1 : (insert x X).card ≤ X.card + 1 := Finset.card_insert_le x X
      simp only [List.length_cons] at hcard
      refine ⟨by simp only [applyOp]; omega, ih (insert x X) (by omega)⟩

private theorem io_numInserts_batchOps {u : ℕ} (b : Batch u) : numInserts (batchOps b) = b.length := by
  induction b with
  | nil => rfl
  | cons _ rest ih => simp [batchOps, numInserts]

private theorem io_numLookups_batchOps {u : ℕ} (b : Batch u) : numLookups (batchOps b) = 0 := by
  induction b with
  | nil => rfl
  | cons _ rest ih => simp [batchOps, numLookups]

private theorem io_card_seqSetState_le {u : ℕ} (X : Finset (Fin (2 ^ u))) (H : List (Batch u)) :
    (seqSetState X H).card ≤ X.card + totalOps H := by
  induction H generalizing X with
  | nil => simp [totalOps]
  | cons b rest ih =>
      have h1 : (applyBatch X b).card ≤ X.card + b.length :=
        le_trans (Finset.card_union_le X b.toFinset)
          (Nat.add_le_add_left (List.toFinset_card_le b) X.card)
      have h2 := ih (applyBatch X b)
      simp only [seqSetState_cons, totalOps, List.map_cons, List.sum_cons] at h2 ⊢
      omega

private theorem io_IsValidBatchSeqFrom_append {u : ℕ} (U X : Finset (Fin (2 ^ u)))
    (H₁ H₂ : List (Batch u)) :
    IsValidBatchSeqFrom U X (H₁ ++ H₂) ↔
      IsValidBatchSeqFrom U X H₁ ∧ IsValidBatchSeqFrom U (seqSetState X H₁) H₂ := by
  induction H₁ generalizing X with
  | nil => simp [IsValidBatchSeqFrom]
  | cons b rest ih =>
      simp only [List.cons_append, IsValidBatchSeqFrom, seqSetState_cons,
        ih (applyBatch X b), and_assoc]

private theorem io_IsValidBatchSeqFrom_prefix {u : ℕ} (U X : Finset (Fin (2 ^ u)))
    (H : List (Batch u)) (k : ℕ) (hH : IsValidBatchSeqFrom U X H) :
    IsValidBatchSeqFrom U X (H.take k) := by
  have h : H = H.take k ++ H.drop k := (List.take_append_drop k H).symm
  rw [h, io_IsValidBatchSeqFrom_append] at hH
  exact hH.1

private theorem io_totalOps_append {u : ℕ} (H₁ H₂ : List (Batch u)) :
    totalOps (H₁ ++ H₂) = totalOps H₁ + totalOps H₂ := by
  simp [totalOps, List.map_append, List.sum_append]

theorem io_totalOps_take_le {u : ℕ} (H : List (Batch u)) (k : ℕ) :
    totalOps (H.take k) ≤ totalOps H := by
  have h : H = H.take k ++ H.drop k := (List.take_append_drop k H).symm
  conv_rhs => rw [h]
  rw [io_totalOps_append]
  omega

private theorem runIOClean_spec {u bCell S M_ram : ℕ}
    (D : IOMembershipStructure u bCell S M_ram) (M_init : Mem bCell S) (c_init : Fin (2 ^ M_ram))
    (L N : ℕ) (H : List (Batch u))
    (hvalid : IsValidBatchSeqFrom Finset.univ ∅ H)
    (hops : totalOps H ≤ N) :
    let s := runIOClean D M_init c_init L N H
    (execIOSeqFrom D M_init c_init ∅ s.1).1 = s.2.1 ∧
    (execIOSeqFrom D M_init c_init ∅ s.1).2.1 = s.2.2.1 ∧
    (execIOSeqFrom D M_init c_init ∅ s.1).2.2.1 = seqSetState ∅ H ∧
    (execIOSeqFrom D M_init c_init ∅ s.1).2.2.2.2 = s.2.2.2.2.1 ∧
    IsDeleteFreeDistinct s.1 ∧
    IsValidSeqFrom N ∅ s.1 ∧
    numInserts s.1 = totalOps H ∧
    s.2.2.2.1 + numLookups s.1 = N ∧
    (L + 1) * numLookups s.1 ≤ s.2.2.2.2.1 ∧
    (0 < s.2.2.2.1 →
      ∀ x : Fin (2 ^ u), (execIOTree s.2.1 (D.tree s.2.2.1 (.lookup x))).2.2.2 ≤ L) := by
  induction H using List.reverseRecOn with
  | nil =>
      have hc := ioCleanLoop_spec D L N M_init c_init ∅
      refine ⟨hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2.1,
        io_isDeleteFreeDistinctFrom_of_isOnlyLookups ∅ _ hc.1,
        io_isValidSeqFrom_of_isOnlyLookups N ∅ _ hc.1 (by simp),
        io_numInserts_of_isOnlyLookups _ hc.1, ?_, ?_, hc.2.2.2.2.2.2.2⟩
      · simp only [runIOClean, runIOCleanAux]
        rw [io_numLookups_of_isOnlyLookups _ hc.1]; exact hc.2.1
      · simp only [runIOClean, runIOCleanAux]
        rw [io_numLookups_of_isOnlyLookups _ hc.1]; exact hc.2.2.2.2.2.2.1
  | append_singleton H b ih =>
      rw [io_IsValidBatchSeqFrom_append] at hvalid
      have hb : IsValidBatch Finset.univ (seqSetState ∅ H) b := hvalid.2.1
      have htot : totalOps (H ++ [b]) = totalOps H + b.length := by
        simp [totalOps]
      have hs := ih hvalid.1 (by omega)
      rw [runIOClean_append_singleton]
      set s := runIOClean D M_init c_init L N H
      set rB := execIOSeqFrom D s.2.1 s.2.2.1 ∅ (batchOps b)
      set rC := ioCleanLoop D L s.2.2.2.1 rB.1 rB.2.1
      set X := seqSetState ∅ H
      set X' := applyBatch X b
      have hrc := ioCleanLoop_spec D L s.2.2.2.1 rB.1 rB.2.1 X'
      have hXcard : X.card ≤ totalOps H := by
        simpa [X] using io_card_seqSetState_le (∅ : Finset (Fin (2 ^ u))) H
      have hX'card : X'.card ≤ totalOps H + b.length :=
        le_trans (Finset.card_union_le _ _) (Nat.add_le_add hXcard (List.toFinset_card_le b))
      have hind := execIOSeqFrom_state_indep D s.2.1 s.2.2.1 X ∅ (batchOps b)
      have hsetB : (execIOSeqFrom D s.2.1 s.2.2.1 X (batchOps b)).2.2.1 = X' := by
        rw [execIOSeqFrom_setState, io_applyOps_batchOps]
      have hsetS : applyOps ∅ s.1 = X := by
        rw [← execIOSeqFrom_setState D M_init c_init ∅ s.1, hs.2.2.1]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hrc.2.2.2.2.2.2.2⟩
      · simp only [applyIOCleanBatch, execIOSeqFrom_append]
        rw [hs.1, hs.2.1, hs.2.2.1, hind.1, hind.2.1, hsetB]
        exact hrc.2.2.1
      · simp only [applyIOCleanBatch, execIOSeqFrom_append]
        rw [hs.1, hs.2.1, hs.2.2.1, hind.1, hind.2.1, hsetB]
        exact hrc.2.2.2.1
      · simp only [applyIOCleanBatch, execIOSeqFrom_append, seqSetState_append, seqSetState_cons,
          seqSetState_nil]
        rw [hs.1, hs.2.1, hs.2.2.1, hind.1, hind.2.1, hsetB]
        exact hrc.2.2.2.2.1
      · simp only [applyIOCleanBatch, execIOSeqFrom_append]
        rw [hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hind.1, hind.2.1, hsetB, hind.2.2, hrc.2.2.2.2.2.1]
      · simp only [applyIOCleanBatch, IsDeleteFreeDistinct]
        rw [isDeleteFreeDistinctFrom_append, isDeleteFreeDistinctFrom_append, hsetS,
          io_applyOps_batchOps]
        exact ⟨hs.2.2.2.2.1,
          io_isDeleteFreeDistinctFrom_batchOps X b hb.2.1 (fun x hx => (hb.2.2 x hx).2),
          io_isDeleteFreeDistinctFrom_of_isOnlyLookups X' rC.1 hrc.1⟩
      · simp only [applyIOCleanBatch]
        rw [isValidSeqFrom_append, isValidSeqFrom_append, hsetS, io_applyOps_batchOps]
        exact ⟨hs.2.2.2.2.2.1,
          io_isValidSeqFrom_batchOps N X b (by omega),
          io_isValidSeqFrom_of_isOnlyLookups N X' rC.1 hrc.1 (by omega)⟩
      · change numInserts (s.1 ++ (batchOps b ++ rC.1)) = totalOps (H ++ [b])
        rw [numInserts_append, numInserts_append, io_numInserts_batchOps,
          io_numInserts_of_isOnlyLookups rC.1 hrc.1, hs.2.2.2.2.2.2.1, htot, add_zero]
      · change rC.2.2.2.1 + numLookups (s.1 ++ (batchOps b ++ rC.1)) = N
        rw [numLookups_append, numLookups_append, io_numLookups_batchOps,
          io_numLookups_of_isOnlyLookups rC.1 hrc.1, zero_add]
        have h1 : s.2.2.2.1 + numLookups s.1 = N := hs.2.2.2.2.2.2.2.1
        have h2 : rC.2.2.2.1 + rC.1.length = s.2.2.2.1 := hrc.2.1
        omega
      · change (L + 1) * numLookups (s.1 ++ (batchOps b ++ rC.1)) ≤
          s.2.2.2.2.1 + (rB.2.2.2.2 + rC.2.2.2.2)
        rw [numLookups_append, numLookups_append, io_numLookups_batchOps,
          io_numLookups_of_isOnlyLookups rC.1 hrc.1, zero_add, Nat.mul_add]
        have h1 : (L + 1) * numLookups s.1 ≤ s.2.2.2.2.1 := hs.2.2.2.2.2.2.2.2.1
        have h2 : (L + 1) * rC.1.length ≤ rC.2.2.2.2 := hrc.2.2.2.2.2.2.1
        omega

theorem io_roTree_amq_valid_of_isDeltaValid {u bCell S M_ram : ℕ}
    {N L : ℕ} {δ : ℝ} {D : IOMembershipStructure u bCell S M_ram}
    {M : Mem bCell S} {c : Fin (2 ^ M_ram)} {X : Finset (Fin (2 ^ u))}
    (hN : 0 < N) (hX : X.card ≤ N)
    (hdv : IsIODeltaValid D δ M c X)
    (hclean : ∀ x : Fin (2 ^ u), (execIOTree M (D.tree c (.lookup x))).2.2.2 ≤ L) :
    (mkIOCacheStruct L D).IsValidState N (1 + δ * (2 : ℝ) ^ u / (N : ℝ)) X M c := by
  have heval : ∀ x : Fin (2 ^ u),
      ((mkIOCacheStruct L D).rtree c x).eval M =
        (execIOTree M (D.tree c (.lookup x))).2.2.1 :=
    fun x => extractIOROTree_eval_of_probes_le L M (D.tree c (.lookup x)) (hclean x)
  refine ⟨fun x hx => ?_, ?_⟩
  · rw [heval x]
    exact hdv.1 x (Finset.mem_inter.mp hx).1
  · have hsub :
        ((mkIOCacheStruct L D).active c).filter (fun x => ((mkIOCacheStruct L D).rtree c x).eval M = true) ⊆
          X ∪ Finset.univ.filter (fun x : Fin (2 ^ u) =>
            x ∉ X ∧ (execIOTree M (D.tree c (.lookup x))).2.2.1 = true) := by
      intro x hx
      rw [Finset.mem_filter] at hx
      by_cases hxX : x ∈ X
      · exact Finset.mem_union_left _ hxX
      · exact Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxX, by rw [← heval x]; exact hx.2⟩)
    have hcard_nat :
        (((mkIOCacheStruct L D).active c).filter
            (fun x => ((mkIOCacheStruct L D).rtree c x).eval M = true)).card ≤
          X.card + (Finset.univ.filter fun x : Fin (2 ^ u) =>
            x ∉ X ∧ (execIOTree M (D.tree c (.lookup x))).2.2.1 = true).card :=
      le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    have hcardR :
        ((((mkIOCacheStruct L D).active c).filter
            (fun x => ((mkIOCacheStruct L D).rtree c x).eval M = true)).card : ℝ) ≤
          (X.card : ℝ) + ((Finset.univ.filter fun x : Fin (2 ^ u) =>
            x ∉ X ∧ (execIOTree M (D.tree c (.lookup x))).2.2.1 = true).card : ℝ) := by
      exact_mod_cast hcard_nat
    have hXR : (X.card : ℝ) ≤ (N : ℝ) := by exact_mod_cast hX
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hmul : (1 + δ * (2 : ℝ) ^ u / (N : ℝ)) * (N : ℝ) = (N : ℝ) + δ * (2 : ℝ) ^ u := by
      field_simp
    linarith [hdv.2]

/-- **Internal-RAM-aware amortized `CLEAN`-state `δ`-AMQ reduction (Proposition 8.1(3) driver):**
reduces any `(u, bCell, S, M_ram)` structure `D` starting from arbitrary `(M_init, c_init)`
with asymmetric amortized external I/Os `(tu, tq)` to a causal `DecOnlinePlayer` over
`mkIOCacheStruct L D` (cache budget `M_ram` bits). -/
theorem io_amortized_clean_amq_reduction
    {u bCell S M_ram : ℕ} (N L N' : ℕ) (hN : 16 ≤ N) (_hL : 1 ≤ L) (_hN'1 : 1 ≤ N')
    (hN' : N' ≤ N - 1)
    (δ tu tq : ℝ) (htu0 : 0 ≤ tu) (_htq0 : 0 ≤ tq)
    (hSlow : tu * (N' : ℝ) + tq * (N : ℝ) < ((L + 1 : ℕ) : ℝ) * (N : ℝ))
    (T' : ℕ)
    (hCost : ∀ mu mq : ℕ, mu ≤ N' → mu + mq ≤ 2 * N - 2 →
      tu * (mu : ℝ) + tq * (mq : ℝ) ≤ (T' : ℝ) * (N' : ℝ))
    (D : IOMembershipStructure u bCell S M_ram) (M_init : Mem bCell S) (c_init : Fin (2 ^ M_ram))
    (hD : ∀ seq : List (Op u),
      IsValidSeq N u seq → IsDeleteFreeDistinct seq →
      N ≤ seq.length → seq.length ≤ 2 * N →
      CorrectlyExecutesIODeltaAMQAsymmetricFrom D M_init c_init δ seq tu tq) :
    let st := mkIOCacheStruct L D
    let Λ₀ : ℝ := 1 + δ * (2 : ℝ) ^ u / (N : ℝ)
    ∃ (M₀ : Mem bCell S) (v₀ : Fin st.numCache)
      (P : DecOnlinePlayer st ∅ N' M₀ v₀),
      st.IsValidState N Λ₀ ∅ M₀ v₀ ∧
      ∀ H : List (Batch u), IsValidBatchSeq Finset.univ ∅ N' H →
        (∀ i : ℕ, 1 ≤ i → i ≤ H.length →
          st.IsValidState N Λ₀ (seqSetState ∅ (H.take i))
            (P.memOf (H.take i)) (P.cacheOf (H.take i))) ∧
        P.totalCost H ≤ T' * N' := by
  intro st Λ₀
  let s0 := runIOClean D M_init c_init L N []
  let M₀ : Mem bCell S := s0.2.1
  let v₀ : Fin st.numCache := s0.2.2.1
  have hRemPos : ∀ H' : List (Batch u),
      IsValidBatchSeqFrom Finset.univ ∅ H' → totalOps H' ≤ N' →
      0 < (runIOClean D M_init c_init L N H').2.2.2.1 := by
    intro H' hvalid hops
    have hs := runIOClean_spec D M_init c_init L N H' hvalid (by omega)
    set s := runIOClean D M_init c_init L N H'
    by_contra hzero
    have hnl : numLookups s.1 = N := by have := hs.2.2.2.2.2.2.2.1; omega
    have hni : numInserts s.1 = totalOps H' := hs.2.2.2.2.2.2.1
    have hlen : s.1.length = totalOps H' + N := by
      have := io_numInserts_add_numLookups_of_deleteFree ∅ s.1 hs.2.2.2.2.1; omega
    have hval : IsValidSeq N u s.1 :=
      ⟨by intro hnil; simp [hnil] at hlen; omega, hs.2.2.2.2.2.1⟩
    have hcorr := hD s.1 hval hs.2.2.2.2.1 (by omega) (by omega)
    have htotLo : ((L + 1 : ℕ) : ℝ) * (N : ℝ) ≤ (s.2.2.2.2.1 : ℝ) := by
      have : (L + 1) * N ≤ s.2.2.2.2.1 := by rw [← hnl]; exact hs.2.2.2.2.2.2.2.2.1
      exact_mod_cast this
    have htotHi : (s.2.2.2.2.1 : ℝ) ≤ tu * (N' : ℝ) + tq * (N : ℝ) := by
      have h1 : (s.2.2.2.2.1 : ℝ) ≤ tu * (numInserts s.1 : ℝ) + tq * (numLookups s.1 : ℝ) := by
        simpa [hs.2.2.2.1] using hcorr.2
      have hniLe : (numInserts s.1 : ℝ) ≤ (N' : ℝ) := by rw [hni]; exact_mod_cast hops
      have hmul := mul_le_mul_of_nonneg_left hniLe htu0
      rw [hnl] at h1
      linarith
    linarith
  have hAMQValid : ∀ H' : List (Batch u),
      IsValidBatchSeqFrom Finset.univ ∅ H' → totalOps H' ≤ N' →
      st.IsValidState N Λ₀ (seqSetState ∅ H')
        (runIOClean D M_init c_init L N H').2.1
        (runIOClean D M_init c_init L N H').2.2.1 := by
    intro H' hvalid hops
    have hs := runIOClean_spec D M_init c_init L N H' hvalid (by omega)
    have hpos := hRemPos H' hvalid hops
    set s := runIOClean D M_init c_init L N H'
    have hclean := hs.2.2.2.2.2.2.2.2.2 hpos
    have hlenS : s.1.length ≤ 2 * N - 2 := by
      have h1 := io_numInserts_add_numLookups_of_deleteFree ∅ s.1 hs.2.2.2.2.1
      have h2 := hs.2.2.2.2.2.2.1
      have h3 := hs.2.2.2.2.2.2.2.1
      omega
    let pad : List (Op u) := List.replicate (N - s.1.length) (Op.lookup 0)
    have hpad : IsOnlyLookups pad := io_isOnlyLookups_replicate _ 0
    let seq : List (Op u) := s.1 ++ pad
    have hlenSeq : N ≤ seq.length ∧ seq.length ≤ 2 * N := by
      simp only [seq, pad, List.length_append, List.length_replicate]; omega
    have hsetS : applyOps ∅ s.1 = seqSetState ∅ H' := by
      rw [← execIOSeqFrom_setState D M_init c_init ∅ s.1, hs.2.2.1]
    have hcardX : (seqSetState ∅ H').card ≤ N := by
      have hc := io_card_seqSetState_le (∅ : Finset (Fin (2 ^ u))) H'
      simp only [Finset.card_empty, zero_add] at hc; omega
    have hval : IsValidSeq N u seq := by
      refine ⟨by intro hnil; simp [hnil] at hlenSeq; omega, ?_⟩
      rw [isValidSeqFrom_append, hsetS]
      exact ⟨hs.2.2.2.2.2.1, io_isValidSeqFrom_of_isOnlyLookups N _ pad hpad hcardX⟩
    have hdf : IsDeleteFreeDistinct seq := by
      simp only [seq, IsDeleteFreeDistinct]
      rw [isDeleteFreeDistinctFrom_append, hsetS]
      exact ⟨hs.2.2.2.2.1, io_isDeleteFreeDistinctFrom_of_isOnlyLookups _ pad hpad⟩
    have hcorr := hD seq hval hdf hlenSeq.1 hlenSeq.2
    have hdv : IsIODeltaValid D δ s.2.1 s.2.2.1 (seqSetState ∅ H') := by
      have h1 := allStepsIODeltaValidFrom_append D δ M_init c_init ∅ s.1 pad hcorr.1
      rw [hs.1, hs.2.1, hsetS] at h1
      exact allStepsIODeltaValidFrom_head D δ s.2.1 s.2.2.1 (seqSetState ∅ H') pad h1
    exact io_roTree_amq_valid_of_isDeltaValid (by omega) hcardX hdv hclean
  let stepFn : List (Batch u) → Mem bCell S × Fin st.numCache × ℕ := fun H =>
    let s := runIOClean D M_init c_init L N H
    (s.2.1, s.2.2.1, s.2.2.2.2.2)
  have hStepDist : ∀ H : List (Batch u), IsValidBatchSeq Finset.univ ∅ N' H →
      ∀ i : ℕ, 1 ≤ i → i ≤ H.length →
        Internal.hammingDist (if i = 1 then M₀ else (stepFn (H.take (i - 1))).1)
          (stepFn (H.take i)).1 ≤ (stepFn (H.take i)).2.2 := by
    intro H _ i hi1 hi2
    have hprev : (if i = 1 then M₀ else (stepFn (H.take (i - 1))).1) =
        (stepFn (H.take (i - 1))).1 := by
      split_ifs with h
      · subst h; rfl
      · rfl
    rw [hprev]
    have hlt : i - 1 < H.length := by omega
    have htake : H.take i = H.take (i - 1) ++ [H[i - 1]] := by
      conv_lhs => rw [show i = (i - 1) + 1 by omega]
      exact List.take_succ_eq_append_getElem hlt
    rw [htake]
    simp only [stepFn, runIOClean_append_singleton, applyIOCleanBatch]
    set sp := runIOClean D M_init c_init L N (H.take (i - 1))
    set rB := execIOSeqFrom D sp.2.1 sp.2.2.1 ∅ (batchOps H[i - 1])
    set rC := ioCleanLoop D L sp.2.2.2.1 rB.1 rB.2.1
    have h1 := hammingDist_execIOSeqFrom_le_probes D sp.2.1 sp.2.2.1 ∅ (batchOps H[i - 1])
    have hrc := ioCleanLoop_spec D L sp.2.2.2.1 rB.1 rB.2.1 ∅
    have h2 : Internal.hammingDist rB.1 rC.2.1 ≤ rC.2.2.2.2 := by
      rw [← hrc.2.2.1, ← hrc.2.2.2.2.2.1]
      exact hammingDist_execIOSeqFrom_le_probes D rB.1 rB.2.1 ∅ rC.1
    exact le_trans (Internal.hammingDist_triangle sp.2.1 rB.1 rC.2.1) (Nat.add_le_add h1 h2)
  let P : DecOnlinePlayer st ∅ N' M₀ v₀ := ⟨stepFn, hStepDist⟩
  refine ⟨M₀, v₀, P, hAMQValid [] trivial (by simp), fun H hH => ⟨?_, ?_⟩⟩
  · intro i hi1 hi2
    have hne : H.take i ≠ [] := by
      intro h0; have := congrArg List.length h0
      rw [List.length_take_of_le hi2] at this; simp at this; omega
    have hmem : P.memOf (H.take i) = (runIOClean D M_init c_init L N (H.take i)).2.1 := by
      simp [DecOnlinePlayer.memOf, hne, P, stepFn]
    have hcache : P.cacheOf (H.take i) = (runIOClean D M_init c_init L N (H.take i)).2.2.1 := by
      simp only [DecOnlinePlayer.cacheOf, hne, ↓reduceIte, P, stepFn]
      rfl
    rw [hmem, hcache]
    exact hAMQValid (H.take i) (io_IsValidBatchSeqFrom_prefix Finset.univ ∅ H i hH.2.2)
      (le_trans (io_totalOps_take_le H i) hH.2.1)
  · have hsumEq : ∀ k : ℕ, k ≤ H.length →
        ∑ i ∈ Finset.range k, (stepFn (H.take (i + 1))).2.2 +
          (runIOClean D M_init c_init L N []).2.2.2.2.1 =
        (runIOClean D M_init c_init L N (H.take k)).2.2.2.2.1 := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
          have htake : H.take (k + 1) = H.take k ++ [H[k]] :=
            List.take_succ_eq_append_getElem (by omega)
          rw [Finset.sum_range_succ, htake]
          have hprev := ih (by omega)
          simp only [stepFn, runIOClean_append_singleton] at hprev ⊢
          omega
    have hsumLe : P.totalCost H ≤ (runIOClean D M_init c_init L N H).2.2.2.2.1 := by
      have h := hsumEq H.length le_rfl
      rw [List.take_length] at h
      change ∑ i ∈ Finset.range H.length, (stepFn (H.take (i + 1))).2.2 ≤ _
      omega
    have hs := runIOClean_spec D M_init c_init L N H hH.2.2 (by have := hH.2.1; omega)
    have hpos := hRemPos H hH.2.2 hH.2.1
    set s := runIOClean D M_init c_init L N H
    have hlenS : s.1.length ≤ 2 * N - 2 := by
      have h1 := io_numInserts_add_numLookups_of_deleteFree ∅ s.1 hs.2.2.2.2.1
      have h2 := hs.2.2.2.2.2.2.1
      have h3 := hs.2.2.2.2.2.2.2.1
      have h4 := hH.2.1
      omega
    let pad : List (Op u) := List.replicate (N - s.1.length) (Op.lookup 0)
    have hpad : IsOnlyLookups pad := io_isOnlyLookups_replicate _ 0
    let seq : List (Op u) := s.1 ++ pad
    have hlenSeq : N ≤ seq.length ∧ seq.length ≤ 2 * N - 2 := by
      simp only [seq, pad, List.length_append, List.length_replicate]; omega
    have hsetS : applyOps ∅ s.1 = seqSetState ∅ H := by
      rw [← execIOSeqFrom_setState D M_init c_init ∅ s.1, hs.2.2.1]
    have hcardX : (seqSetState ∅ H).card ≤ N := by
      have hc := io_card_seqSetState_le (∅ : Finset (Fin (2 ^ u))) H
      simp only [Finset.card_empty, zero_add] at hc; have := hH.2.1; omega
    have hval : IsValidSeq N u seq := by
      refine ⟨by intro hnil; simp [hnil] at hlenSeq; omega, ?_⟩
      rw [isValidSeqFrom_append, hsetS]
      exact ⟨hs.2.2.2.2.2.1, io_isValidSeqFrom_of_isOnlyLookups N _ pad hpad hcardX⟩
    have hdf : IsDeleteFreeDistinct seq := by
      simp only [seq, IsDeleteFreeDistinct]
      rw [isDeleteFreeDistinctFrom_append, hsetS]
      exact ⟨hs.2.2.2.2.1, io_isDeleteFreeDistinctFrom_of_isOnlyLookups _ pad hpad⟩
    have hcorr := hD seq hval hdf hlenSeq.1 (by omega)
    have hple : s.2.2.2.2.1 ≤ (execIOSeqFrom D M_init c_init ∅ seq).2.2.2.2 := by
      rw [← hs.2.2.2.1]
      simp only [seq, execIOSeqFrom_append]
      exact Nat.le_add_right _ _
    have hmu : numInserts seq ≤ N' := by
      rw [numInserts_append, io_numInserts_of_isOnlyLookups pad hpad, add_zero,
        hs.2.2.2.2.2.2.1]
      exact hH.2.1
    have hsumCounts : numInserts seq + numLookups seq ≤ 2 * N - 2 := by
      rw [io_numInserts_add_numLookups_of_deleteFree ∅ seq hdf]; exact hlenSeq.2
    have hcast : (s.2.2.2.2.1 : ℝ) ≤ ((T' * N' : ℕ) : ℝ) := by
      have h1 : (s.2.2.2.2.1 : ℝ) ≤ ((execIOSeqFrom D M_init c_init ∅ seq).2.2.2.2 : ℝ) := by
        exact_mod_cast hple
      have h3 := hCost (numInserts seq) (numLookups seq) hmu hsumCounts
      push_cast
      exact le_trans (le_trans h1 hcorr.2) h3
    exact le_trans hsumLe (by exact_mod_cast hcast)

/-- Symmetric amortized `CLEAN`-state `δ`-AMQ reduction for `(u, bCell, S, M_ram)`. -/
theorem io_symmetric_clean_amq_reduction
    {u bCell S M_ram : ℕ} (N T : ℕ) (hN : 16 ≤ N) (hT : 1 ≤ T) (δ : ℝ)
    (D : IOMembershipStructure u bCell S M_ram) (M_init : Mem bCell S) (c_init : Fin (2 ^ M_ram))
    (hD : ∀ seq : List (Op u),
      IsValidSeq N u seq → IsDeleteFreeDistinct seq →
      N ≤ seq.length → seq.length ≤ 2 * N →
      CorrectlyExecutesIODeltaAMQWithinAmortizedFrom D M_init c_init δ seq (T : ℝ)) :
    let st := mkIOCacheStruct (2 * T) D
    let Λ₀ : ℝ := 1 + δ * (2 : ℝ) ^ u / (N : ℝ)
    ∃ (M₀ : Mem bCell S) (v₀ : Fin st.numCache)
      (P : DecOnlinePlayer st ∅ (N - 1) M₀ v₀),
      st.IsValidState N Λ₀ ∅ M₀ v₀ ∧
      ∀ H : List (Batch u), IsValidBatchSeq Finset.univ ∅ (N - 1) H →
        (∀ i : ℕ, 1 ≤ i → i ≤ H.length →
          st.IsValidState N Λ₀ (seqSetState ∅ (H.take i))
            (P.memOf (H.take i)) (P.cacheOf (H.take i))) ∧
        P.totalCost H ≤ 2 * T * (N - 1) := by
  refine io_amortized_clean_amq_reduction N (2 * T) (N - 1) hN (by omega) (by omega) le_rfl
    δ (T : ℝ) (T : ℝ) (Nat.cast_nonneg T) (Nat.cast_nonneg T) ?_ (2 * T) ?_ D M_init c_init ?_
  · have hnat : T * (N - 1) + T * N < (2 * T + 1) * N := by
      have : T * (N - 1) ≤ T * N := Nat.mul_le_mul_left T (Nat.sub_le N 1)
      calc T * (N - 1) + T * N ≤ T * N + T * N := Nat.add_le_add_right this _
        _ = 2 * T * N := by ring
        _ < 2 * T * N + N := Nat.lt_add_of_pos_right (by omega)
        _ = (2 * T + 1) * N := by ring
    exact_mod_cast hnat
  · intro mu mq _ hsum
    have hnat : T * mu + T * mq ≤ 2 * T * (N - 1) := by
      calc T * mu + T * mq = T * (mu + mq) := by ring
        _ ≤ T * (2 * N - 2) := Nat.mul_le_mul_left T hsum
        _ = 2 * T * (N - 1) := by rw [show 2 * N - 2 = 2 * (N - 1) by omega]; ring
    exact_mod_cast hnat
  · intro seq hval hdf hlo hhi
    have hc := hD seq hval hdf hlo hhi
    refine ⟨hc.1, ?_⟩
    have hlen : (seq.length : ℝ) = (numInserts seq : ℝ) + (numLookups seq : ℝ) := by
      exact_mod_cast (io_numInserts_add_numLookups_of_deleteFree ∅ seq hdf).symm
    have h := hc.2
    rw [hlen] at h
    linarith

end CellProbeMembership.Decoupled
