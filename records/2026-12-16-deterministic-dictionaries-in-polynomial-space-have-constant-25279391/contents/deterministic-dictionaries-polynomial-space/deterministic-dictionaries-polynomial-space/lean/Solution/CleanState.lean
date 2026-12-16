import Solution.Defs

/-!
# Section 2: Read-Only Tree Extraction, Hamming Distance, Batch Sequences, and Clean-State Reductions

This file implements:
1. Read-only decision trees (`ROTree w S`), evaluation, depth, root-reading padding, and value
   bypassing.
2. Lemma 2.1 (`extractROTree`): extracting a depth-`≤ L` read-only tree agreeing with a mutable
   `DecisionTree w S` on every memory state where the probe count is `≤ L`.
3. Memory Hamming distance (`hammingDist`) and sequential execution splitting (`execSeqFrom_append`).
4. Delete-free distinct-key batch sequences (`Batch`, `IsValidBatch`, `IsValidBatchSeq`,
   `filterBatch`).
5. Reductions from `MembershipStructure w S` to causal delete-free batch players:
   - `worst_case_query_reduction` (for Theorem 1.1(a)),
   - `amortized_clean_reduction` (unified `CLEAN` loop for Theorem 1.1(b) and Corollary 1.2), and
   - `symmetric_clean_reduction` (direct specialization to `CorrectlyExecutesWithinAmortized`).
-/

namespace CellProbeMembership.Internal

/-! ## 1. Read-Only Decision Trees -/

/-- Finite rooted deterministic read-only decision tree over `[S]` and `U_w`. -/
inductive ROTree (w S : ℕ) where
  | halt (y : Bool)
  | read (a : Fin S) (next : Fin (2 ^ w) → ROTree w S)

namespace ROTree

/-- Evaluate a read-only decision tree on memory state `M`. -/
def eval {w S : ℕ} (M : Mem w S) : ROTree w S → Bool
  | .halt y => y
  | .read a next => (next (M a)).eval M

/-- Maximum number of internal `READ` nodes along any root-to-leaf path. -/
def depth {w S : ℕ} : ROTree w S → ℕ
  | .halt _ => 0
  | .read _ next => 1 + Finset.univ.sup (fun v => (next v).depth)

@[simp]
theorem eval_halt {w S : ℕ} (M : Mem w S) (y : Bool) :
    (ROTree.halt y : ROTree w S).eval M = y := rfl

@[simp]
theorem eval_read {w S : ℕ} (M : Mem w S) (a : Fin S) (next : Fin (2 ^ w) → ROTree w S) :
    (ROTree.read a next).eval M = (next (M a)).eval M := rfl

@[simp]
theorem depth_halt {w S : ℕ} (y : Bool) :
    (ROTree.halt y : ROTree w S).depth = 0 := rfl

@[simp]
theorem depth_read {w S : ℕ} (a : Fin S) (next : Fin (2 ^ w) → ROTree w S) :
    (ROTree.read a next).depth = 1 + Finset.univ.sup (fun v => (next v).depth) := rfl

theorem depth_child_lt {w S : ℕ} (a : Fin S) (next : Fin (2 ^ w) → ROTree w S)
    (v : Fin (2 ^ w)) :
    (next v).depth < (ROTree.read a next).depth := by
  have hle : (next v).depth ≤ Finset.univ.sup (fun u => (next u).depth) :=
    Finset.le_sup (f := fun u => (next u).depth) (Finset.mem_univ v)
  simp only [depth_read]
  omega

theorem depth_read_le_iff {w S L : ℕ} (a : Fin S) (next : Fin (2 ^ w) → ROTree w S) :
    (ROTree.read a next).depth ≤ L + 1 ↔ ∀ v : Fin (2 ^ w), (next v).depth ≤ L := by
  simp only [depth_read, Nat.add_comm 1, Nat.add_le_add_iff_right, Finset.sup_le_iff,
    Finset.mem_univ, true_implies]

/-- Predicate that a read-only decision tree performs a `READ` at its root. -/
def isRootReading {w S : ℕ} : ROTree w S → Prop
  | .halt _ => False
  | .read _ _ => True

instance instDecidablePredIsRootReading {w S : ℕ} :
    DecidablePred (@isRootReading w S)
  | .halt _ => isFalse id
  | .read _ _ => isTrue trivial

/-- Address probed at the root of a root-reading tree. -/
def rootAddr {w S : ℕ} : (t : ROTree w S) → t.isRootReading → Fin S
  | .halt _, h => False.elim h
  | .read a _, _ => a

@[simp]
theorem rootAddr_read {w S : ℕ} (a : Fin S) (next : Fin (2 ^ w) → ROTree w S) :
    (ROTree.read a next).rootAddr trivial = a := rfl

/-- Replace a root `.halt y` with a dummy read of address `0` halting with `y`. -/
def padRoot {w S : ℕ} (hS : 0 < S) : ROTree w S → ROTree w S
  | .halt y => .read ⟨0, hS⟩ (fun _ => .halt y)
  | .read a next => .read a next

theorem padRoot_isRootReading {w S : ℕ} (hS : 0 < S) (t : ROTree w S) :
    (t.padRoot hS).isRootReading := by
  cases t <;> trivial

theorem padRoot_eval {w S : ℕ} (hS : 0 < S) (M : Mem w S) (t : ROTree w S) :
    (t.padRoot hS).eval M = t.eval M := by
  cases t <;> rfl

theorem padRoot_depth_le {w S L : ℕ} (hS : 0 < S) (t : ROTree w S)
    (hL : 1 ≤ L) (hd : t.depth ≤ L) :
    (t.padRoot hS).depth ≤ L := by
  cases t with
  | halt y =>
      simp only [padRoot, depth_read, depth_halt]
      have hsup : Finset.univ.sup (fun _ : Fin (2 ^ w) => (0 : ℕ)) = 0 :=
        Nat.eq_zero_of_le_zero (Finset.sup_le fun _ _ => Nat.le_refl 0)
      omega
  | read a next =>
      simpa [padRoot] using hd

/-- Recursively short-circuit every `READ a` whose value is specified by `val`. -/
def bypass {w S : ℕ} (val : Fin S → Option (Fin (2 ^ w))) : ROTree w S → ROTree w S
  | .halt y => .halt y
  | .read a next =>
      match val a with
      | some u => (next u).bypass val
      | none => .read a (fun v => (next v).bypass val)

theorem bypass_depth_le {w S : ℕ} (val : Fin S → Option (Fin (2 ^ w))) (t : ROTree w S) :
    (t.bypass val).depth ≤ t.depth := by
  induction t with
  | halt y => exact Nat.le_refl 0
  | read a next ih =>
      simp only [bypass]
      cases hval : val a with
      | some u =>
          exact le_trans (ih u) (Nat.le_of_lt (depth_child_lt a next u))
      | none =>
          simp only [depth_read]
          apply Nat.add_le_add_left
          exact Finset.sup_mono_fun fun v _ => ih v

theorem bypass_depth_lt_of_root {w S : ℕ} (val : Fin S → Option (Fin (2 ^ w)))
    (a : Fin S) (next : Fin (2 ^ w) → ROTree w S) (hval : (val a).isSome) :
    ((ROTree.read a next).bypass val).depth + 1 ≤ (ROTree.read a next).depth := by
  rcases Option.isSome_iff_exists.mp hval with ⟨u, hu⟩
  simp only [bypass, hu]
  exact Nat.succ_le_of_lt (lt_of_le_of_lt (bypass_depth_le val (next u)) (depth_child_lt a next u))

theorem bypass_depth_lt_of_isRootReading {w S : ℕ} (val : Fin S → Option (Fin (2 ^ w)))
    (t : ROTree w S) (ht : t.isRootReading) (hval : (val (t.rootAddr ht)).isSome) :
    (t.bypass val).depth + 1 ≤ t.depth := by
  cases t with
  | halt _ => exact False.elim ht
  | read a next => exact bypass_depth_lt_of_root val a next hval

theorem bypass_depth_le_sub_one_of_root {w S L : ℕ} (val : Fin S → Option (Fin (2 ^ w)))
    (a : Fin S) (next : Fin (2 ^ w) → ROTree w S)
    (hval : (val a).isSome) (hd : (ROTree.read a next).depth ≤ L) :
    ((ROTree.read a next).bypass val).depth ≤ L - 1 := by
  have hlt := bypass_depth_lt_of_root val a next hval
  omega

theorem bypass_depth_le_sub_one_of_isRootReading {w S L : ℕ}
    (val : Fin S → Option (Fin (2 ^ w))) (t : ROTree w S) (ht : t.isRootReading)
    (hval : (val (t.rootAddr ht)).isSome) (hd : t.depth ≤ L) :
    (t.bypass val).depth ≤ L - 1 := by
  have hlt := bypass_depth_lt_of_isRootReading val t ht hval
  omega

theorem bypass_eval {w S : ℕ} (val : Fin S → Option (Fin (2 ^ w)))
    (M : Mem w S) (t : ROTree w S) (hagree : ∀ a u, val a = some u → M a = u) :
    (t.bypass val).eval M = t.eval M := by
  induction t with
  | halt y => rfl
  | read a next ih =>
      simp only [bypass]
      cases hval : val a with
      | some u =>
          have hMa : M a = u := hagree a u hval
          simpa [eval_read, hMa] using ih u
      | none =>
          simpa [eval_read] using ih (M a)

end ROTree

/-! ## 2. Lemma 2.1: Read-Only Tree Extraction -/

/-- Recursive builder for Lemma 2.1, parameterized by remaining probe budget `L` and
partial cache `μ` of cells already read or written along the current path. -/
def buildROTree {w S : ℕ} :
    ℕ → (Fin S → Option (Fin (2 ^ w))) → DecisionTree w S → ROTree w S
  | 0, _, .halt y => .halt y
  | 0, _, _ => .halt false
  | _ + 1, _, .halt y => .halt y
  | L + 1, μ, .write a v next =>
      buildROTree L (fun a' => if a' = a then some v else μ a') next
  | L + 1, μ, .read a next =>
      match μ a with
      | some v => buildROTree L μ (next v)
      | none =>
          .read a (fun v =>
            buildROTree L (fun a' => if a' = a then some v else μ a') (next v))

/-- Extract a depth-`≤ L` read-only decision tree from a mutable `DecisionTree w S`. -/
def extractROTree {w S : ℕ} (L : ℕ) (t : DecisionTree w S) : ROTree w S :=
  buildROTree L (fun _ => none) t

theorem buildROTree_depth_le {w S : ℕ} (L : ℕ)
    (μ : Fin S → Option (Fin (2 ^ w))) (t : DecisionTree w S) :
    (buildROTree L μ t).depth ≤ L := by
  induction L generalizing μ t with
  | zero =>
      cases t <;> simp [buildROTree]
  | succ L ih =>
      cases t with
      | halt y =>
          simp [buildROTree]
      | write a v next =>
          exact le_trans (ih _ next) (Nat.le_succ L)
      | read a next =>
          simp only [buildROTree]
          cases hμ : μ a with
          | some v =>
              exact le_trans (ih μ (next v)) (Nat.le_succ L)
          | none =>
              rw [ROTree.depth_read_le_iff]
              intro v
              exact ih _ (next v)

theorem extractROTree_depth_le {w S : ℕ} (L : ℕ) (t : DecisionTree w S) :
    (extractROTree L t).depth ≤ L :=
  buildROTree_depth_le L (fun _ => none) t

private theorem buildROTree_eval_of_probes_le {w S : ℕ} (L : ℕ)
    (M Mcur : Mem w S) (μ : Fin S → Option (Fin (2 ^ w))) (t : DecisionTree w S)
    (hmatch : ∀ a : Fin S, Mcur a = (μ a).getD (M a))
    (hp : (execTree Mcur t).2.2 ≤ L) :
    (buildROTree L μ t).eval M = (execTree Mcur t).2.1 := by
  induction L generalizing Mcur μ t with
  | zero =>
      cases t with
      | halt y => rfl
      | read a next =>
          simp only [execTree] at hp
          omega
      | write a v next =>
          simp only [execTree] at hp
          omega
  | succ L ih =>
      cases t with
      | halt y => rfl
      | write a v next =>
          simp only [execTree] at hp ⊢
          have hp' : (execTree (updateMem Mcur a v) next).2.2 ≤ L := by omega
          refine ih (updateMem Mcur a v) (fun a' => if a' = a then some v else μ a') next ?_ hp'
          intro a'
          by_cases h : a' = a
          · subst h; simp [updateMem]
          · simp [updateMem, h, hmatch a']
      | read a next =>
          simp only [execTree] at hp ⊢
          have hp' : (execTree Mcur (next (Mcur a))).2.2 ≤ L := by omega
          simp only [buildROTree]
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

theorem extractROTree_eval_of_probes_le {w S : ℕ} (L : ℕ)
    (M : Mem w S) (t : DecisionTree w S)
    (hp : (execTree M t).2.2 ≤ L) :
    (extractROTree L t).eval M = (execTree M t).2.1 :=
  buildROTree_eval_of_probes_le L M M (fun _ => none) t (fun _ => rfl) hp

/-! ## 3. Hamming Distance and Sequential Execution Lemmas -/

/-- Hamming distance `d_H(M₁, M₂) = |{a ∈ [S] : M₁ a ≠ M₂ a}|`. -/
def hammingDist {w S : ℕ} (M₁ M₂ : Mem w S) : ℕ :=
  (Finset.univ.filter (fun a : Fin S => M₁ a ≠ M₂ a)).card

@[simp]
theorem hammingDist_self {w S : ℕ} (M : Mem w S) :
    hammingDist M M = 0 := by
  simp [hammingDist]

theorem hammingDist_symm {w S : ℕ} (M₁ M₂ : Mem w S) :
    hammingDist M₁ M₂ = hammingDist M₂ M₁ := by
  unfold hammingDist
  congr 1
  ext a
  simp [ne_comm]

theorem hammingDist_triangle {w S : ℕ} (M₁ M₂ M₃ : Mem w S) :
    hammingDist M₁ M₃ ≤ hammingDist M₁ M₂ + hammingDist M₂ M₃ := by
  unfold hammingDist
  calc
    (Finset.univ.filter (fun a : Fin S => M₁ a ≠ M₃ a)).card
        ≤ ((Finset.univ.filter (fun a : Fin S => M₁ a ≠ M₂ a)) ∪
            (Finset.univ.filter (fun a : Fin S => M₂ a ≠ M₃ a))).card := by
          apply Finset.card_le_card
          intro a ha
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
          by_cases h : M₁ a = M₂ a
          · exact Or.inr (h ▸ ha)
          · exact Or.inl h
    _ ≤ (Finset.univ.filter (fun a : Fin S => M₁ a ≠ M₂ a)).card +
        (Finset.univ.filter (fun a : Fin S => M₂ a ≠ M₃ a)).card :=
          Finset.card_union_le _ _

theorem hammingDist_le_card {w S : ℕ} (M₁ M₂ : Mem w S) :
    hammingDist M₁ M₂ ≤ S := by
  unfold hammingDist
  simpa using Finset.card_filter_le (Finset.univ : Finset (Fin S)) (fun a => M₁ a ≠ M₂ a)

theorem hammingDist_updateMem_le {w S : ℕ} (M : Mem w S) (a : Fin S) (v : Fin (2 ^ w)) :
    hammingDist M (updateMem M a v) ≤ 1 := by
  unfold hammingDist
  calc
    (Finset.univ.filter (fun a' : Fin S => M a' ≠ updateMem M a v a')).card
        ≤ ({a} : Finset (Fin S)).card := by
          apply Finset.card_le_card
          intro a' ha'
          have hdiff : M a' ≠ updateMem M a v a' := (Finset.mem_filter.mp ha').2
          simp only [Finset.mem_singleton]
          by_contra hne
          exact hdiff (by simp [updateMem, hne])
    _ = 1 := Finset.card_singleton a

theorem hammingDist_execTree_le_probes {w S : ℕ} (M : Mem w S) (t : DecisionTree w S) :
    hammingDist M (execTree M t).1 ≤ (execTree M t).2.2 := by
  induction t generalizing M with
  | halt y =>
      simp [execTree]
  | read a next ih =>
      simp only [execTree]
      exact le_trans (ih (M a) M) (Nat.le_succ _)
  | write a v next ih =>
      simp only [execTree]
      have h1 := hammingDist_updateMem_le M a v
      have h2 := ih (updateMem M a v)
      have htri := hammingDist_triangle M (updateMem M a v) (execTree (updateMem M a v) next).1
      omega

theorem hammingDist_execSeqFrom_le_probes {w S : ℕ} (D : MembershipStructure w S)
    (M : Mem w S) (X : Finset (Fin (2 ^ w))) (seq : List (Op w)) :
    hammingDist M (execSeqFrom D M X seq).1 ≤ (execSeqFrom D M X seq).2.2.2 := by
  induction seq generalizing M X with
  | nil =>
      simp [execSeqFrom]
  | cons σ rest ih =>
      simp only [execSeqFrom]
      have h1 := hammingDist_execTree_le_probes M (D.tree σ)
      have h2 := ih (execTree M (D.tree σ)).1 (applyOp X σ)
      have htri := hammingDist_triangle M (execTree M (D.tree σ)).1
        (execSeqFrom D (execTree M (D.tree σ)).1 (applyOp X σ) rest).1
      omega

theorem execSeqFrom_append {w S : ℕ} (D : MembershipStructure w S)
    (M : Mem w S) (X : Finset (Fin (2 ^ w))) (seq₁ seq₂ : List (Op w)) :
    execSeqFrom D M X (seq₁ ++ seq₂) =
      let r1 := execSeqFrom D M X seq₁
      let r2 := execSeqFrom D r1.1 r1.2.1 seq₂
      (r2.1, r2.2.1, r1.2.2.1 && r2.2.2.1, r1.2.2.2 + r2.2.2.2) := by
  induction seq₁ generalizing M X with
  | nil =>
      simp [execSeqFrom]
  | cons σ rest ih =>
      simp only [List.cons_append, execSeqFrom, ih, Bool.and_assoc, Nat.add_assoc]

/-- Pure set-state transition over a sequence of operations. -/
def applyOps {w : ℕ} (X : Finset (Fin (2 ^ w))) : List (Op w) → Finset (Fin (2 ^ w))
  | [] => X
  | σ :: rest => applyOps (applyOp X σ) rest

@[simp]
theorem applyOps_nil {w : ℕ} (X : Finset (Fin (2 ^ w))) :
    applyOps X [] = X := rfl

@[simp]
theorem applyOps_cons {w : ℕ} (X : Finset (Fin (2 ^ w))) (σ : Op w) (rest : List (Op w)) :
    applyOps X (σ :: rest) = applyOps (applyOp X σ) rest := rfl

theorem applyOps_append {w : ℕ} (X : Finset (Fin (2 ^ w))) (seq₁ seq₂ : List (Op w)) :
    applyOps X (seq₁ ++ seq₂) = applyOps (applyOps X seq₁) seq₂ := by
  induction seq₁ generalizing X with
  | nil => rfl
  | cons σ rest ih => exact ih (applyOp X σ)

theorem execSeqFrom_setState {w S : ℕ} (D : MembershipStructure w S)
    (M : Mem w S) (X : Finset (Fin (2 ^ w))) (seq : List (Op w)) :
    (execSeqFrom D M X seq).2.1 = applyOps X seq := by
  induction seq generalizing M X with
  | nil => rfl
  | cons σ rest ih => exact ih (execTree M (D.tree σ)).1 (applyOp X σ)

theorem execSeqFrom_mem_indep {w S : ℕ} (D : MembershipStructure w S)
    (M : Mem w S) (X₁ X₂ : Finset (Fin (2 ^ w))) (seq : List (Op w)) :
    (execSeqFrom D M X₁ seq).1 = (execSeqFrom D M X₂ seq).1 := by
  induction seq generalizing M X₁ X₂ with
  | nil => rfl
  | cons σ rest ih => exact ih (execTree M (D.tree σ)).1 (applyOp X₁ σ) (applyOp X₂ σ)

theorem execSeqFrom_probes_indep {w S : ℕ} (D : MembershipStructure w S)
    (M : Mem w S) (X₁ X₂ : Finset (Fin (2 ^ w))) (seq : List (Op w)) :
    (execSeqFrom D M X₁ seq).2.2.2 = (execSeqFrom D M X₂ seq).2.2.2 := by
  induction seq generalizing M X₁ X₂ with
  | nil => rfl
  | cons σ rest ih =>
      simp only [execSeqFrom]
      rw [ih (execTree M (D.tree σ)).1 (applyOp X₁ σ) (applyOp X₂ σ)]

theorem allLookupsBoundedFrom_append {w S : ℕ} (D : MembershipStructure w S)
    (M : Mem w S) (X : Finset (Fin (2 ^ w))) (d : ℕ) (seq₁ seq₂ : List (Op w)) :
    allLookupsBoundedFrom D M d (seq₁ ++ seq₂) ↔
      allLookupsBoundedFrom D M d seq₁ ∧
      allLookupsBoundedFrom D (execSeqFrom D M X seq₁).1 d seq₂ := by
  induction seq₁ generalizing M X with
  | nil =>
      simp [allLookupsBoundedFrom, execSeqFrom]
  | cons σ rest ih =>
      simp only [List.cons_append, allLookupsBoundedFrom, execSeqFrom,
        ih (execTree M (D.tree σ)).1 (applyOp X σ), and_assoc]

theorem isValidSeqFrom_append {w : ℕ} (N : ℕ) (X : Finset (Fin (2 ^ w)))
    (seq₁ seq₂ : List (Op w)) :
    IsValidSeqFrom N X (seq₁ ++ seq₂) ↔
      IsValidSeqFrom N X seq₁ ∧ IsValidSeqFrom N (applyOps X seq₁) seq₂ := by
  induction seq₁ generalizing X with
  | nil =>
      simp [IsValidSeqFrom]
  | cons σ rest ih =>
      simp only [List.cons_append, IsValidSeqFrom, applyOps_cons, ih (applyOp X σ), and_assoc]

theorem isDeleteFreeDistinctFrom_append {w : ℕ} (X : Finset (Fin (2 ^ w)))
    (seq₁ seq₂ : List (Op w)) :
    IsDeleteFreeDistinctFrom X (seq₁ ++ seq₂) ↔
      IsDeleteFreeDistinctFrom X seq₁ ∧ IsDeleteFreeDistinctFrom (applyOps X seq₁) seq₂ := by
  induction seq₁ generalizing X with
  | nil =>
      simp [IsDeleteFreeDistinctFrom]
  | cons σ rest ih =>
      cases σ with
      | lookup x =>
          simp only [List.cons_append, IsDeleteFreeDistinctFrom, applyOps_cons, applyOp]
          exact ih X
      | insert x =>
          simp only [List.cons_append, IsDeleteFreeDistinctFrom, applyOps_cons, applyOp,
            ih (insert x X), and_assoc]
      | delete x =>
          simp [IsDeleteFreeDistinctFrom]

theorem numInserts_append {w : ℕ} (seq₁ seq₂ : List (Op w)) :
    numInserts (seq₁ ++ seq₂) = numInserts seq₁ + numInserts seq₂ :=
  List.countP_append

theorem numLookups_append {w : ℕ} (seq₁ seq₂ : List (Op w)) :
    numLookups (seq₁ ++ seq₂) = numLookups seq₁ + numLookups seq₂ :=
  List.countP_append

private theorem applyOps_of_isOnlyLookups {w : ℕ} (X : Finset (Fin (2 ^ w)))
    (lkp : List (Op w)) (hl : IsOnlyLookups lkp) :
    applyOps X lkp = X := by
  induction lkp with
  | nil => rfl
  | cons σ rest ih =>
      cases σ with
      | lookup x => exact ih hl
      | insert _ => exact False.elim hl
      | delete _ => exact False.elim hl

private theorem isValidSeqFrom_of_isOnlyLookups {w : ℕ} (N : ℕ)
    (X : Finset (Fin (2 ^ w))) (lkp : List (Op w))
    (hl : IsOnlyLookups lkp) (hX : X.card ≤ N) :
    IsValidSeqFrom N X lkp := by
  induction lkp with
  | nil => trivial
  | cons σ rest ih =>
      cases σ with
      | lookup x => exact ⟨hX, ih hl⟩
      | insert _ => exact False.elim hl
      | delete _ => exact False.elim hl

private theorem isDeleteFreeDistinctFrom_of_isOnlyLookups {w : ℕ}
    (X : Finset (Fin (2 ^ w))) (lkp : List (Op w)) (hl : IsOnlyLookups lkp) :
    IsDeleteFreeDistinctFrom X lkp := by
  induction lkp with
  | nil => trivial
  | cons σ rest ih =>
      cases σ with
      | lookup x => exact ih hl
      | insert _ => exact False.elim hl
      | delete _ => exact False.elim hl

private theorem isTrailingLookupFrom_of_isOnlyLookups {w : ℕ}
    (X : Finset (Fin (2 ^ w))) (lkp : List (Op w)) (hl : IsOnlyLookups lkp) :
    IsTrailingLookupFrom X lkp := by
  cases lkp with
  | nil => trivial
  | cons σ rest =>
      cases σ with
      | lookup x => exact hl
      | insert _ => exact False.elim hl
      | delete _ => exact False.elim hl

private theorem isOnlyLookups_replicate {w : ℕ} (k : ℕ) (x : Fin (2 ^ w)) :
    IsOnlyLookups (List.replicate k (Op.lookup x)) := by
  induction k with
  | zero => trivial
  | succ k ih => exact ih

private theorem numInserts_of_isOnlyLookups {w : ℕ} (lkp : List (Op w))
    (hl : IsOnlyLookups lkp) :
    numInserts lkp = 0 := by
  induction lkp with
  | nil => rfl
  | cons σ rest ih =>
      cases σ with
      | lookup x => simpa [numInserts] using ih hl
      | insert _ => exact False.elim hl
      | delete _ => exact False.elim hl

private theorem numLookups_of_isOnlyLookups {w : ℕ} (lkp : List (Op w))
    (hl : IsOnlyLookups lkp) :
    numLookups lkp = lkp.length := by
  induction lkp with
  | nil => rfl
  | cons σ rest ih =>
      cases σ with
      | lookup x =>
          have h := ih hl
          simp only [numLookups, List.countP_cons, ↓reduceIte, List.length_cons] at h ⊢
          omega
      | insert _ => exact False.elim hl
      | delete _ => exact False.elim hl

private theorem numInserts_add_numLookups_of_deleteFree {w : ℕ}
    (X : Finset (Fin (2 ^ w))) (seq : List (Op w))
    (hdf : IsDeleteFreeDistinctFrom X seq) :
    numInserts seq + numLookups seq = seq.length := by
  induction seq generalizing X with
  | nil => rfl
  | cons σ rest ih =>
      cases σ with
      | lookup x =>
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

/-! ## 4. Delete-Free Distinct-Key Batch Sequences -/

/-- A delete-free batch is a list of keys to be inserted. -/
abbrev Batch (w : ℕ) := List (Fin (2 ^ w))

/-- Convert a batch of keys into the corresponding list of `Op.insert` operations. -/
def batchOps {w : ℕ} (b : Batch w) : List (Op w) :=
  b.map Op.insert

/-- Set-state transition induced by inserting all keys of batch `b`. -/
def applyBatch {w : ℕ} (X : Finset (Fin (2 ^ w))) (b : Batch w) : Finset (Fin (2 ^ w)) :=
  X ∪ b.toFinset

/-- A batch `b` is `(U, X)`-valid if it is nonempty, pairwise distinct, and contained in `U \ X`. -/
def IsValidBatch {w : ℕ} (U X : Finset (Fin (2 ^ w))) (b : Batch w) : Prop :=
  b ≠ [] ∧ b.Nodup ∧ ∀ x ∈ b, x ∈ U ∧ x ∉ X

/-- Inductive validity of a list of batches starting from set state `X`. -/
def IsValidBatchSeqFrom {w : ℕ} (U X : Finset (Fin (2 ^ w))) : List (Batch w) → Prop
  | [] => True
  | b :: rest => IsValidBatch U X b ∧ IsValidBatchSeqFrom U (applyBatch X b) rest

/-- Final set state after applying a sequence of batches starting from `X`. -/
def seqSetState {w : ℕ} (X : Finset (Fin (2 ^ w))) : List (Batch w) → Finset (Fin (2 ^ w))
  | [] => X
  | b :: rest => seqSetState (applyBatch X b) rest

/-- Total number of insertions across a list of batches. -/
def totalOps {w : ℕ} (H : List (Batch w)) : ℕ :=
  (H.map List.length).sum

/-- A nonempty batch sequence with at most `N'` total insertions, valid over `U` from `X_init`. -/
def IsValidBatchSeq {w : ℕ} (U X_init : Finset (Fin (2 ^ w))) (N' : ℕ)
    (H : List (Batch w)) : Prop :=
  H ≠ [] ∧ totalOps H ≤ N' ∧ IsValidBatchSeqFrom U X_init H

/-- Remove from batch `b` all keys already present in `X_cur`. -/
def filterBatch {w : ℕ} (X_cur : Finset (Fin (2 ^ w))) (b : Batch w) : Batch w :=
  b.filter (fun x => decide (x ∉ X_cur))

@[simp]
theorem seqSetState_nil {w : ℕ} (X : Finset (Fin (2 ^ w))) :
    seqSetState X [] = X := rfl

@[simp]
theorem seqSetState_cons {w : ℕ} (X : Finset (Fin (2 ^ w))) (b : Batch w)
    (rest : List (Batch w)) :
    seqSetState X (b :: rest) = seqSetState (applyBatch X b) rest := rfl

theorem seqSetState_append {w : ℕ} (X : Finset (Fin (2 ^ w)))
    (H₁ H₂ : List (Batch w)) :
    seqSetState X (H₁ ++ H₂) = seqSetState (seqSetState X H₁) H₂ := by
  induction H₁ generalizing X with
  | nil => rfl
  | cons b rest ih => exact ih (applyBatch X b)

theorem subset_seqSetState {w : ℕ} (X : Finset (Fin (2 ^ w))) (H : List (Batch w)) :
    X ⊆ seqSetState X H := by
  induction H generalizing X with
  | nil => exact Finset.Subset.refl X
  | cons b rest ih =>
      exact Finset.Subset.trans Finset.subset_union_left (ih (applyBatch X b))

@[simp]
theorem totalOps_nil {w : ℕ} : totalOps ([] : List (Batch w)) = 0 := rfl

@[simp]
theorem totalOps_cons {w : ℕ} (b : Batch w) (rest : List (Batch w)) :
    totalOps (b :: rest) = b.length + totalOps rest := rfl

theorem totalOps_append {w : ℕ} (H₁ H₂ : List (Batch w)) :
    totalOps (H₁ ++ H₂) = totalOps H₁ + totalOps H₂ := by
  simp [totalOps, List.map_append, List.sum_append]

theorem totalOps_take_le {w : ℕ} (H : List (Batch w)) (i : ℕ) :
    totalOps (H.take i) ≤ totalOps H := by
  have h : H.take i ++ H.drop i = H := List.take_append_drop i H
  have hsum : totalOps (H.take i) + totalOps (H.drop i) = totalOps H := by
    rw [← totalOps_append, h]
  omega

theorem card_seqSetState_le {w : ℕ} (X : Finset (Fin (2 ^ w))) (H : List (Batch w)) :
    (seqSetState X H).card ≤ X.card + totalOps H := by
  induction H generalizing X with
  | nil => simp
  | cons b rest ih =>
      have h1 : (applyBatch X b).card ≤ X.card + b.length := by
        calc
          (X ∪ b.toFinset).card ≤ X.card + b.toFinset.card := Finset.card_union_le _ _
          _ ≤ X.card + b.length := Nat.add_le_add_left (List.toFinset_card_le b) _
      have h2 := ih (applyBatch X b)
      simp only [seqSetState_cons, totalOps_cons]
      omega

theorem IsValidBatchSeqFrom_append {w : ℕ} (U X : Finset (Fin (2 ^ w)))
    (H₁ H₂ : List (Batch w)) :
    IsValidBatchSeqFrom U X (H₁ ++ H₂) ↔
      IsValidBatchSeqFrom U X H₁ ∧ IsValidBatchSeqFrom U (seqSetState X H₁) H₂ := by
  induction H₁ generalizing X with
  | nil =>
      simp [IsValidBatchSeqFrom]
  | cons b rest ih =>
      simp only [List.cons_append, IsValidBatchSeqFrom, seqSetState_cons,
        ih (applyBatch X b), and_assoc]

theorem IsValidBatchSeqFrom_mono_U {w : ℕ} {U₁ U₂ : Finset (Fin (2 ^ w))}
    (hU : U₁ ⊆ U₂) (X : Finset (Fin (2 ^ w))) (H : List (Batch w))
    (hH : IsValidBatchSeqFrom U₁ X H) :
    IsValidBatchSeqFrom U₂ X H := by
  induction H generalizing X with
  | nil => trivial
  | cons b rest ih =>
      refine ⟨⟨hH.1.1, hH.1.2.1, fun x hx => ⟨hU (hH.1.2.2 x hx).1, (hH.1.2.2 x hx).2⟩⟩, ?_⟩
      exact ih (applyBatch X b) hH.2

theorem IsValidBatchSeqFrom_prefix {w : ℕ} (U X : Finset (Fin (2 ^ w)))
    (H : List (Batch w)) (i : ℕ) (hH : IsValidBatchSeqFrom U X H) :
    IsValidBatchSeqFrom U X (H.take i) := by
  have hsplit : H.take i ++ H.drop i = H := List.take_append_drop i H
  rw [← hsplit, IsValidBatchSeqFrom_append] at hH
  exact hH.1

theorem filterBatch_valid {w : ℕ} {U X X_cur : Finset (Fin (2 ^ w))} {b : Batch w}
    (_hX : X ⊆ X_cur) (hb : IsValidBatch U X b) (hne : filterBatch X_cur b ≠ []) :
    IsValidBatch U X_cur (filterBatch X_cur b) := by
  refine ⟨hne, hb.2.1.filter _, ?_⟩
  intro x hx
  have hmem := List.mem_filter.mp hx
  exact ⟨(hb.2.2 x hmem.1).1, of_decide_eq_true hmem.2⟩

theorem filterBatch_length_le {w : ℕ} (X_cur : Finset (Fin (2 ^ w))) (b : Batch w) :
    (filterBatch X_cur b).length ≤ b.length :=
  List.length_filter_le _ _

theorem applyBatch_filterBatch_supset {w : ℕ} {X X_cur : Finset (Fin (2 ^ w))}
    (hX : X ⊆ X_cur) (b : Batch w) :
    applyBatch X b ⊆ applyBatch X_cur (filterBatch X_cur b) := by
  intro x hx
  simp only [applyBatch, Finset.mem_union, List.mem_toFinset] at hx ⊢
  rcases hx with hx | hx
  · exact Or.inl (hX hx)
  · by_cases hxc : x ∈ X_cur
    · exact Or.inl hxc
    · exact Or.inr (List.mem_filter.mpr ⟨hx, decide_eq_true hxc⟩)

private theorem applyBatch_insert_cons {w : ℕ} (X : Finset (Fin (2 ^ w)))
    (x : Fin (2 ^ w)) (tl : Batch w) :
    applyBatch (insert x X) tl = applyBatch X (x :: tl) := by
  ext y
  simp only [applyBatch, Finset.mem_union, Finset.mem_insert, List.toFinset_cons]
  tauto

private theorem applyOps_batchOps {w : ℕ} (X : Finset (Fin (2 ^ w))) (b : Batch w) :
    applyOps X (batchOps b) = applyBatch X b := by
  induction b generalizing X with
  | nil => simp [batchOps, applyBatch]
  | cons x tl ih =>
      change applyOps (insert x X) (batchOps tl) = applyBatch X (x :: tl)
      rw [ih (insert x X), applyBatch_insert_cons]

private theorem numInserts_batchOps {w : ℕ} (b : Batch w) :
    numInserts (batchOps b) = b.length := by
  induction b with
  | nil => rfl
  | cons x tl ih =>
      simp only [batchOps, List.map_cons, numInserts, List.countP_cons, ↓reduceIte,
        List.length_cons] at ih ⊢
      omega

private theorem numLookups_batchOps {w : ℕ} (b : Batch w) :
    numLookups (batchOps b) = 0 := by
  simp [batchOps, numLookups]

private theorem isValidSeqFrom_batchOps {w : ℕ} (N : ℕ) (X : Finset (Fin (2 ^ w)))
    (b : Batch w) (hcard : X.card + b.length ≤ N) :
    IsValidSeqFrom N X (batchOps b) := by
  induction b generalizing X with
  | nil => trivial
  | cons x tl ih =>
      simp only [batchOps, List.map_cons, IsValidSeqFrom, applyOp]
      have hins : (insert x X).card ≤ X.card + 1 := Finset.card_insert_le x X
      refine ⟨by simp only [List.length_cons] at hcard; omega, ?_⟩
      exact ih (insert x X) (by simp only [List.length_cons] at hcard; omega)

private theorem isDeleteFreeDistinctFrom_batchOps {w : ℕ}
    (X : Finset (Fin (2 ^ w))) (b : Batch w)
    (hnd : b.Nodup) (hfresh : ∀ x ∈ b, x ∉ X) :
    IsDeleteFreeDistinctFrom X (batchOps b) := by
  induction b generalizing X with
  | nil => trivial
  | cons x tl ih =>
      rw [List.nodup_cons] at hnd
      simp only [batchOps, List.map_cons, IsDeleteFreeDistinctFrom]
      refine ⟨hfresh x List.mem_cons_self, ih (insert x X) hnd.2 ?_⟩
      intro y hy
      simp only [Finset.mem_insert, not_or]
      refine ⟨?_, hfresh y (List.mem_cons_of_mem x hy)⟩
      rintro rfl
      exact hnd.1 hy

private theorem isTrailingLookupFrom_batchOps_append {w : ℕ}
    (X : Finset (Fin (2 ^ w))) (b : Batch w) (rest : List (Op w))
    (hnd : b.Nodup) (hfresh : ∀ x ∈ b, x ∉ X)
    (hrest : IsTrailingLookupFrom (applyBatch X b) rest) :
    IsTrailingLookupFrom X (batchOps b ++ rest) := by
  induction b generalizing X with
  | nil =>
      simpa [batchOps, applyBatch] using hrest
  | cons x tl ih =>
      rw [List.nodup_cons] at hnd
      simp only [batchOps, List.map_cons, List.cons_append, IsTrailingLookupFrom]
      refine ⟨hfresh x List.mem_cons_self, ih (insert x X) hnd.2 ?_ ?_⟩
      · intro y hy
        simp only [Finset.mem_insert, not_or]
        refine ⟨?_, hfresh y (List.mem_cons_of_mem x hy)⟩
        rintro rfl
        exact hnd.1 hy
      · rwa [applyBatch_insert_cons]

/-- Flatten a sequence of batches into a single operation list of `Op.insert`s. -/
def allBatchOps {w : ℕ} : List (Batch w) → List (Op w)
  | [] => []
  | b :: rest => batchOps b ++ allBatchOps rest

private theorem allBatchOps_append {w : ℕ} (H₁ H₂ : List (Batch w)) :
    allBatchOps (H₁ ++ H₂) = allBatchOps H₁ ++ allBatchOps H₂ := by
  induction H₁ with
  | nil => rfl
  | cons b rest ih => simp [allBatchOps, ih, List.append_assoc]

private theorem allBatchOps_length {w : ℕ} (H : List (Batch w)) :
    (allBatchOps H).length = totalOps H := by
  induction H with
  | nil => rfl
  | cons b rest ih => simp [allBatchOps, batchOps, ih]

private theorem numInserts_allBatchOps {w : ℕ} (H : List (Batch w)) :
    numInserts (allBatchOps H) = totalOps H := by
  induction H with
  | nil => rfl
  | cons b rest ih =>
      simp [allBatchOps, numInserts_append, numInserts_batchOps, ih]

private theorem numLookups_allBatchOps {w : ℕ} (H : List (Batch w)) :
    numLookups (allBatchOps H) = 0 := by
  induction H with
  | nil => rfl
  | cons b rest ih =>
      simp [allBatchOps, numLookups_append, numLookups_batchOps, ih]

private theorem applyOps_allBatchOps {w : ℕ} (X : Finset (Fin (2 ^ w)))
    (H : List (Batch w)) :
    applyOps X (allBatchOps H) = seqSetState X H := by
  induction H generalizing X with
  | nil => rfl
  | cons b rest ih =>
      simp [allBatchOps, applyOps_append, applyOps_batchOps, ih]

private theorem isValidSeqFrom_allBatchOps {w : ℕ} (N : ℕ)
    (X : Finset (Fin (2 ^ w))) (H : List (Batch w))
    (hcard : X.card + totalOps H ≤ N) :
    IsValidSeqFrom N X (allBatchOps H) := by
  induction H generalizing X with
  | nil => trivial
  | cons b rest ih =>
      rw [allBatchOps, isValidSeqFrom_append, applyOps_batchOps]
      have h1 : (applyBatch X b).card ≤ X.card + b.length := by
        calc
          (X ∪ b.toFinset).card ≤ X.card + b.toFinset.card := Finset.card_union_le _ _
          _ ≤ X.card + b.length := Nat.add_le_add_left (List.toFinset_card_le b) _
      simp only [totalOps_cons] at hcard
      exact ⟨isValidSeqFrom_batchOps N X b (by omega), ih (applyBatch X b) (by omega)⟩

private theorem isTrailingLookupFrom_allBatchOps_append_lookups {w : ℕ}
    (U X : Finset (Fin (2 ^ w))) (H : List (Batch w)) (lkp : List (Op w))
    (hH : IsValidBatchSeqFrom U X H) (hl : IsOnlyLookups lkp) :
    IsTrailingLookupFrom X (allBatchOps H ++ lkp) := by
  induction H generalizing X with
  | nil =>
      exact isTrailingLookupFrom_of_isOnlyLookups X lkp hl
  | cons b rest ih =>
      rw [allBatchOps, List.append_assoc]
      exact isTrailingLookupFrom_batchOps_append X b (allBatchOps rest ++ lkp)
        hH.1.2.1 (fun x hx => (hH.1.2.2 x hx).2) (ih (applyBatch X b) hH.2)

/-! ## 5. Reductions to Causal Delete-Free Batch Players -/

private def runWCAux {w S : ℕ} (D : MembershipStructure w S) :
    Mem w S → ℕ → List (Batch w) → Mem w S × ℕ
  | M, lastC, [] => (M, lastC)
  | M, _, b :: rest =>
      let r := execSeqFrom D M ∅ (batchOps b)
      runWCAux D r.1 r.2.2.2 rest

private theorem runWCAux_append {w S : ℕ} (D : MembershipStructure w S)
    (M : Mem w S) (lastC : ℕ) (H₁ H₂ : List (Batch w)) :
    runWCAux D M lastC (H₁ ++ H₂) =
      let s := runWCAux D M lastC H₁
      runWCAux D s.1 s.2 H₂ := by
  induction H₁ generalizing M lastC with
  | nil => rfl
  | cons b rest ih => exact ih _ _

private theorem runWCAux_mem_eq {w S : ℕ} (D : MembershipStructure w S)
    (M : Mem w S) (lastC : ℕ) (H : List (Batch w)) :
    (runWCAux D M lastC H).1 = (execSeqFrom D M ∅ (allBatchOps H)).1 := by
  induction H generalizing M lastC with
  | nil => rfl
  | cons b rest ih =>
      simp only [runWCAux, allBatchOps, execSeqFrom_append]
      rw [ih, execSeqFrom_mem_indep D _ ∅ (execSeqFrom D M ∅ (batchOps b)).2.1]

/-- **Worst-case query reduction (for Theorem 1.1(a)):** reduces a data structure with worst-case
lookup probe count `≤ d` and amortized insert cost `tu` on trailing-lookup sequences of length `N`
to a causal delete-free batch player over depth-`≤ d` read-only trees with total Hamming budget
`(⌈tu⌉ + 2 d) (N - 1)`. -/
theorem worst_case_query_reduction
    {w S : ℕ} (N d : ℕ) (hN : 16 ≤ N) (_hd : 1 ≤ d)
    (tu : ℝ) (_htu0 : 0 ≤ tu)
    (D : MembershipStructure w S)
    (hD : ∀ seq : List (Op w),
      IsValidSeq N w seq → IsTrailingLookupSeq seq → seq.length = N →
      CorrectlyExecutesWorstCaseQuery D seq tu d) :
    let R : Fin (2 ^ w) → ROTree w S := fun x => extractROTree d (D.tree (.lookup x))
    ∃ (M₀ : Mem w S) (step : List (Batch w) → Mem w S × ℕ),
      (∀ x : Fin (2 ^ w), (R x).eval M₀ = false) ∧
      ∀ H : List (Batch w), IsValidBatchSeq Finset.univ ∅ (N - 1) H →
        (∀ i : ℕ, 1 ≤ i → i ≤ H.length →
          ∀ x : Fin (2 ^ w),
            (R x).eval (step (H.take i)).1 = decide (x ∈ seqSetState ∅ (H.take i))) ∧
        (∀ i : ℕ, 1 ≤ i → i ≤ H.length →
          hammingDist (if i = 1 then M₀ else (step (H.take (i - 1))).1)
            (step (H.take i)).1 ≤ (step (H.take i)).2) ∧
        ∑ i ∈ Finset.range H.length, (step (H.take (i + 1))).2 ≤
          (Nat.ceil tu + 2 * d) * (N - 1) := by
  intro R
  let M₀ : Mem w S := zeroMem w S
  let step : List (Batch w) → Mem w S × ℕ := fun H => runWCAux D M₀ 0 H
  refine ⟨M₀, step, ?_, ?_⟩
  · intro x
    let seq : List (Op w) := Op.lookup x :: List.replicate (N - 1) (Op.lookup 0)
    have hlkp : IsOnlyLookups seq := isOnlyLookups_replicate (N - 1) 0
    have hval : IsValidSeq N w seq :=
      ⟨List.cons_ne_nil _ _, isValidSeqFrom_of_isOnlyLookups N ∅ seq hlkp (by simp)⟩
    have htrail : IsTrailingLookupSeq seq :=
      isTrailingLookupFrom_of_isOnlyLookups ∅ seq hlkp
    have hlen : seq.length = N := by simp [seq]; omega
    have hcorr := hD seq hval htrail hlen
    have hout : (execTree M₀ (D.tree (.lookup x))).2.1 = false := by
      have h1 := hcorr.1
      simp only [seq, execSeqFrom, Bool.and_eq_true, beq_iff_eq, Finset.notMem_empty,
        decide_false] at h1
      exact h1.1
    have hprobes : (execTree M₀ (D.tree (.lookup x))).2.2 ≤ d := hcorr.2.1.1
    rw [extractROTree_eval_of_probes_le d M₀ (D.tree (.lookup x)) hprobes, hout]
  · intro H hH
    refine ⟨?_, ?_, ?_⟩
    · intro i hi1 hi2 x
      let H' := H.take i
      have hH'valid : IsValidBatchSeqFrom Finset.univ ∅ H' :=
        IsValidBatchSeqFrom_prefix Finset.univ ∅ H i hH.2.2
      have hH'ops : totalOps H' ≤ N - 1 := le_trans (totalOps_take_le H i) hH.2.1
      let ops := allBatchOps H'
      have hopsLen : ops.length ≤ N - 1 := by simpa [ops, allBatchOps_length] using hH'ops
      let lkp : List (Op w) := Op.lookup x :: List.replicate (N - 1 - ops.length) (Op.lookup 0)
      have hlkp : IsOnlyLookups lkp := isOnlyLookups_replicate (N - 1 - ops.length) 0
      let seq : List (Op w) := ops ++ lkp
      have hlen : seq.length = N := by
        simp only [seq, lkp, List.length_append, List.length_cons, List.length_replicate]
        omega
      have hcardX : (seqSetState ∅ H').card ≤ N := by
        have hc := card_seqSetState_le (∅ : Finset (Fin (2 ^ w))) H'
        simp only [Finset.card_empty, zero_add] at hc
        omega
      have hval : IsValidSeq N w seq := by
        refine ⟨by intro hnil; simp [hnil] at hlen; omega, ?_⟩
        rw [isValidSeqFrom_append]
        refine ⟨isValidSeqFrom_allBatchOps N ∅ H' (by simp; omega), ?_⟩
        rw [applyOps_allBatchOps]
        exact isValidSeqFrom_of_isOnlyLookups N (seqSetState ∅ H') lkp hlkp hcardX
      have htrail : IsTrailingLookupSeq seq :=
        isTrailingLookupFrom_allBatchOps_append_lookups Finset.univ ∅ H' lkp hH'valid hlkp
      have hcorr := hD seq hval htrail hlen
      have hmem : (step H').1 = (execSeqFrom D M₀ ∅ ops).1 := runWCAux_mem_eq D M₀ 0 H'
      have hset : (execSeqFrom D M₀ ∅ ops).2.1 = seqSetState ∅ H' := by
        rw [execSeqFrom_setState, applyOps_allBatchOps]
      have hout : (execTree (step H').1 (D.tree (.lookup x))).2.1 =
          decide (x ∈ seqSetState ∅ H') := by
        have h1 := hcorr.1
        rw [execSeqFrom_append] at h1
        simp only [lkp, execSeqFrom, Bool.and_eq_true, beq_iff_eq] at h1
        rw [hmem, ← hset]
        exact h1.2.1
      have hprobes : (execTree (step H').1 (D.tree (.lookup x))).2.2 ≤ d := by
        have h2 := hcorr.2.1
        rw [allLookupsBoundedFrom_append D M₀ ∅ d ops lkp] at h2
        rw [hmem]
        exact h2.2.1
      rw [extractROTree_eval_of_probes_le d (step H').1 (D.tree (.lookup x)) hprobes, hout]
    · intro i hi1 hi2
      have hprev : (if i = 1 then M₀ else (step (H.take (i - 1))).1) =
          (step (H.take (i - 1))).1 := by
        split_ifs with h
        · subst h; rfl
        · rfl
      rw [hprev]
      have hlt : i - 1 < H.length := by omega
      have htake : H.take i = H.take (i - 1) ++ [H[i - 1]] := by
        conv_lhs => rw [show i = (i - 1) + 1 by omega]
        exact List.take_succ_eq_append_getElem hlt
      rw [htake]
      change hammingDist (runWCAux D M₀ 0 (H.take (i - 1))).1
        (runWCAux D M₀ 0 (H.take (i - 1) ++ [H[i - 1]])).1 ≤
        (runWCAux D M₀ 0 (H.take (i - 1) ++ [H[i - 1]])).2
      rw [runWCAux_append]
      exact hammingDist_execSeqFrom_le_probes D (runWCAux D M₀ 0 (H.take (i - 1))).1 ∅
        (batchOps H[i - 1])
    · have hsumEq : ∀ k : ℕ, k ≤ H.length →
          ∑ i ∈ Finset.range k, (step (H.take (i + 1))).2 =
            (execSeqFrom D M₀ ∅ (allBatchOps (H.take k))).2.2.2 := by
        intro k hk
        induction k with
        | zero => simp [allBatchOps, execSeqFrom]
        | succ k ih =>
            rw [Finset.sum_range_succ, ih (by omega)]
            have htake : H.take (k + 1) = H.take k ++ [H[k]] :=
              List.take_succ_eq_append_getElem (by omega)
            rw [htake, allBatchOps_append, execSeqFrom_append]
            have hstep : (step (H.take k ++ [H[k]])).2 =
                (execSeqFrom D (execSeqFrom D M₀ ∅ (allBatchOps (H.take k))).1 ∅
                  (batchOps H[k])).2.2.2 := by
              change (runWCAux D M₀ 0 (H.take k ++ [H[k]])).2 = _
              rw [runWCAux_append]
              dsimp only
              rw [runWCAux_mem_eq]
              rfl
            rw [hstep]
            simp only [allBatchOps, List.append_nil]
            rw [execSeqFrom_probes_indep D
              (execSeqFrom D M₀ ∅ (allBatchOps (H.take k))).1 ∅
              (execSeqFrom D M₀ ∅ (allBatchOps (H.take k))).2.1 (batchOps H[k])]
      have htot := hsumEq H.length (Nat.le_refl _)
      rw [List.take_length] at htot
      rw [htot]
      let ops := allBatchOps H
      have hHops : totalOps H ≤ N - 1 := hH.2.1
      have hopsLen : ops.length ≤ N - 1 := by simpa [ops, allBatchOps_length] using hHops
      let lkp : List (Op w) := List.replicate (N - ops.length) (Op.lookup 0)
      have hlkp : IsOnlyLookups lkp := isOnlyLookups_replicate (N - ops.length) 0
      let seq : List (Op w) := ops ++ lkp
      have hlen : seq.length = N := by
        simp only [seq, lkp, List.length_append, List.length_replicate]
        omega
      have hcardX : (seqSetState ∅ H).card ≤ N := by
        have hc := card_seqSetState_le (∅ : Finset (Fin (2 ^ w))) H
        simp only [Finset.card_empty, zero_add] at hc
        omega
      have hval : IsValidSeq N w seq := by
        refine ⟨by intro hnil; simp [hnil] at hlen; omega, ?_⟩
        rw [isValidSeqFrom_append]
        refine ⟨isValidSeqFrom_allBatchOps N ∅ H (by simp; omega), ?_⟩
        rw [applyOps_allBatchOps]
        exact isValidSeqFrom_of_isOnlyLookups N (seqSetState ∅ H) lkp hlkp hcardX
      have htrail : IsTrailingLookupSeq seq :=
        isTrailingLookupFrom_allBatchOps_append_lookups Finset.univ ∅ H lkp hH.2.2 hlkp
      have hcorr := hD seq hval htrail hlen
      have hple : (execSeqFrom D M₀ ∅ ops).2.2.2 ≤ (execSeqFrom D M₀ ∅ seq).2.2.2 := by
        simp only [seq, execSeqFrom_append]
        exact Nat.le_add_right _ _
      have hni : numInserts seq = totalOps H := by
        simp [seq, ops, numInserts_append, numInserts_allBatchOps,
          numInserts_of_isOnlyLookups lkp hlkp]
      have hnl : numLookups seq = N - ops.length := by
        simp [seq, ops, lkp, numLookups_append, numLookups_allBatchOps,
          numLookups_of_isOnlyLookups lkp hlkp]
      have hcast : ((execSeqFrom D M₀ ∅ ops).2.2.2 : ℝ) ≤
          (((Nat.ceil tu + 2 * d) * (N - 1) : ℕ) : ℝ) := by
        have h1 : ((execSeqFrom D M₀ ∅ ops).2.2.2 : ℝ) ≤
            ((execSeqFrom D M₀ ∅ seq).2.2.2 : ℝ) := by exact_mod_cast hple
        have h2 : ((execSeqFrom D M₀ ∅ seq).2.2.2 : ℝ) ≤
            tu * (numInserts seq : ℝ) + (d : ℝ) * (numLookups seq : ℝ) := hcorr.2.2
        have htuLe : tu ≤ (Nat.ceil tu : ℝ) := Nat.le_ceil tu
        have hniLe : (numInserts seq : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by
          rw [hni]; exact_mod_cast hH.2.1
        have hnlLe : (numLookups seq : ℝ) ≤ ((2 * (N - 1) : ℕ) : ℝ) := by
          rw [hnl]; exact_mod_cast (show N - ops.length ≤ 2 * (N - 1) by omega)
        have hmul1 : tu * (numInserts seq : ℝ) ≤ (Nat.ceil tu : ℝ) * ((N - 1 : ℕ) : ℝ) :=
          mul_le_mul htuLe hniLe (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        have hmul2 : (d : ℝ) * (numLookups seq : ℝ) ≤
            (d : ℝ) * ((2 * (N - 1) : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hnlLe (Nat.cast_nonneg _)
        calc
          ((execSeqFrom D M₀ ∅ ops).2.2.2 : ℝ)
              ≤ tu * (numInserts seq : ℝ) + (d : ℝ) * (numLookups seq : ℝ) := le_trans h1 h2
          _ ≤ (Nat.ceil tu : ℝ) * ((N - 1 : ℕ) : ℝ) + (d : ℝ) * ((2 * (N - 1) : ℕ) : ℝ) :=
                add_le_add hmul1 hmul2
          _ = (((Nat.ceil tu + 2 * d) * (N - 1) : ℕ) : ℝ) := by
                push_cast; ring
      exact_mod_cast hcast

/-! ### Deterministic `CLEAN` Loop for Amortized Reductions -/

private def findSlowKey {w S : ℕ} (D : MembershipStructure w S) (L : ℕ) (M : Mem w S) :
    Option (Fin (2 ^ w)) :=
  (List.finRange (2 ^ w)).find?
    (fun x => decide (L < (execTree M (D.tree (.lookup x))).2.2))

private theorem findSlowKey_eq_none_iff {w S : ℕ} (D : MembershipStructure w S)
    (L : ℕ) (M : Mem w S) :
    findSlowKey D L M = none ↔
      ∀ x : Fin (2 ^ w), (execTree M (D.tree (.lookup x))).2.2 ≤ L := by
  simp [findSlowKey, List.find?_eq_none, List.mem_finRange]

private theorem findSlowKey_eq_some {w S : ℕ} (D : MembershipStructure w S)
    (L : ℕ) (M : Mem w S) {x : Fin (2 ^ w)} (h : findSlowKey D L M = some x) :
    L < (execTree M (D.tree (.lookup x))).2.2 := by
  unfold findSlowKey at h
  have hdec := List.find?_some h
  exact of_decide_eq_true hdec

/-- Execute slow lookups (`> L` probes) until either `rem` reaches `0` or the memory is `L`-clean.
Returns `(cleaningOps, finalMem, remainingBudget, cleaningProbes)`. -/
private def cleanLoop {w S : ℕ} (D : MembershipStructure w S) (L : ℕ) :
    ℕ → Mem w S → List (Op w) × Mem w S × ℕ × ℕ
  | 0, M => ([], M, 0, 0)
  | rem + 1, M =>
      match findSlowKey D L M with
      | none => ([], M, rem + 1, 0)
      | some x =>
          let r1 := execTree M (D.tree (.lookup x))
          let r2 := cleanLoop D L rem r1.1
          (Op.lookup x :: r2.1, r2.2.1, r2.2.2.1, r1.2.2 + r2.2.2.2)

private theorem cleanLoop_spec {w S : ℕ} (D : MembershipStructure w S) (L rem : ℕ)
    (M : Mem w S) (X : Finset (Fin (2 ^ w))) :
    let r := cleanLoop D L rem M
    IsOnlyLookups r.1 ∧
    r.2.2.1 + r.1.length = rem ∧
    (execSeqFrom D M X r.1).1 = r.2.1 ∧
    (execSeqFrom D M X r.1).2.1 = X ∧
    (execSeqFrom D M X r.1).2.2.2 = r.2.2.2 ∧
    (L + 1) * r.1.length ≤ r.2.2.2 ∧
    (0 < r.2.2.1 → ∀ x : Fin (2 ^ w), (execTree r.2.1 (D.tree (.lookup x))).2.2 ≤ L) := by
  induction rem generalizing M with
  | zero =>
      simp [cleanLoop, IsOnlyLookups, execSeqFrom]
  | succ rem ih =>
      simp only [cleanLoop]
      cases hfind : findSlowKey D L M with
      | none =>
          refine ⟨trivial, by simp, rfl, rfl, rfl, by simp, ?_⟩
          intro _
          exact (findSlowKey_eq_none_iff D L M).mp hfind
      | some x =>
          have hslow : L < (execTree M (D.tree (.lookup x))).2.2 :=
            findSlowKey_eq_some D L M hfind
          have hrec := ih (execTree M (D.tree (.lookup x))).1
          refine ⟨hrec.1, ?_, ?_, ?_, ?_, ?_, hrec.2.2.2.2.2.2⟩
          · simp only [List.length_cons]
            have := hrec.2.1
            omega
          · simpa [execSeqFrom, applyOp] using hrec.2.2.1
          · simpa [execSeqFrom, applyOp] using hrec.2.2.2.1
          · simp only [execSeqFrom, applyOp]
            have := hrec.2.2.2.2.1
            omega
          · simp only [List.length_cons, Nat.mul_succ]
            have := hrec.2.2.2.2.2.1
            omega

private def applyCleanBatch {w S : ℕ} (D : MembershipStructure w S) (L : ℕ)
    (M : Mem w S) (rem : ℕ) (b : Batch w) :
    List (Op w) × Mem w S × ℕ × ℕ :=
  let bOps := batchOps b
  let rB := execSeqFrom D M ∅ bOps
  let rC := cleanLoop D L rem rB.1
  (bOps ++ rC.1, rC.2.1, rC.2.2.1, rB.2.2.2 + rC.2.2.2)

private def runCleanAux {w S : ℕ} (D : MembershipStructure w S) (L : ℕ) :
    List (Op w) → Mem w S → ℕ → ℕ → ℕ → List (Batch w) →
    List (Op w) × Mem w S × ℕ × ℕ × ℕ
  | log, M, rem, tot, lastC, [] => (log, M, rem, tot, lastC)
  | log, M, rem, tot, _, b :: rest =>
      let r := applyCleanBatch D L M rem b
      runCleanAux D L (log ++ r.1) r.2.1 r.2.2.1 (tot + r.2.2.2) r.2.2.2 rest

private def runClean {w S : ℕ} (D : MembershipStructure w S) (L N : ℕ)
    (H : List (Batch w)) :
    List (Op w) × Mem w S × ℕ × ℕ × ℕ :=
  let r0 := cleanLoop D L N (zeroMem w S)
  runCleanAux D L r0.1 r0.2.1 r0.2.2.1 r0.2.2.2 0 H

private theorem runCleanAux_append {w S : ℕ} (D : MembershipStructure w S) (L : ℕ)
    (log : List (Op w)) (M : Mem w S) (rem tot lastC : ℕ) (H₁ H₂ : List (Batch w)) :
    runCleanAux D L log M rem tot lastC (H₁ ++ H₂) =
      let s := runCleanAux D L log M rem tot lastC H₁
      runCleanAux D L s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2 H₂ := by
  induction H₁ generalizing log M rem tot lastC with
  | nil => rfl
  | cons b rest ih => exact ih _ _ _ _ _

private theorem runClean_append_singleton {w S : ℕ} (D : MembershipStructure w S)
    (L N : ℕ) (H : List (Batch w)) (b : Batch w) :
    runClean D L N (H ++ [b]) =
      let s := runClean D L N H
      let r := applyCleanBatch D L s.2.1 s.2.2.1 b
      (s.1 ++ r.1, r.2.1, r.2.2.1, s.2.2.2.1 + r.2.2.2, r.2.2.2) := by
  simp only [runClean, runCleanAux_append, runCleanAux]

private theorem runClean_spec {w S : ℕ} (D : MembershipStructure w S) (L N : ℕ)
    (H : List (Batch w))
    (hvalid : IsValidBatchSeqFrom Finset.univ ∅ H)
    (hops : totalOps H ≤ N) :
    let s := runClean D L N H
    (execSeqFrom D (zeroMem w S) ∅ s.1).1 = s.2.1 ∧
    (execSeqFrom D (zeroMem w S) ∅ s.1).2.1 = seqSetState ∅ H ∧
    (execSeqFrom D (zeroMem w S) ∅ s.1).2.2.2 = s.2.2.2.1 ∧
    IsDeleteFreeDistinct s.1 ∧
    IsValidSeqFrom N ∅ s.1 ∧
    numInserts s.1 = totalOps H ∧
    s.2.2.1 + numLookups s.1 = N ∧
    (L + 1) * numLookups s.1 ≤ s.2.2.2.1 ∧
    (0 < s.2.2.1 → ∀ x : Fin (2 ^ w), (execTree s.2.1 (D.tree (.lookup x))).2.2 ≤ L) := by
  induction H using List.reverseRecOn with
  | nil =>
      have hc := cleanLoop_spec D L N (zeroMem w S) ∅
      refine ⟨hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1,
        isDeleteFreeDistinctFrom_of_isOnlyLookups ∅ _ hc.1,
        isValidSeqFrom_of_isOnlyLookups N ∅ _ hc.1 (by simp),
        numInserts_of_isOnlyLookups _ hc.1, ?_, ?_, hc.2.2.2.2.2.2⟩
      · simp only [runClean, runCleanAux]
        rw [numLookups_of_isOnlyLookups _ hc.1]; exact hc.2.1
      · simp only [runClean, runCleanAux]
        rw [numLookups_of_isOnlyLookups _ hc.1]; exact hc.2.2.2.2.2.1
  | append_singleton H b ih =>
      rw [IsValidBatchSeqFrom_append] at hvalid
      have hb : IsValidBatch Finset.univ (seqSetState ∅ H) b := hvalid.2.1
      have htot : totalOps (H ++ [b]) = totalOps H + b.length := by simp [totalOps_append]
      have hs := ih hvalid.1 (by omega)
      rw [runClean_append_singleton]
      set s := runClean D L N H
      set rB := execSeqFrom D s.2.1 ∅ (batchOps b)
      set rC := cleanLoop D L s.2.2.1 rB.1
      set X := seqSetState ∅ H
      set X' := applyBatch X b
      have hrc := cleanLoop_spec D L s.2.2.1 rB.1 X'
      have hXcard : X.card ≤ totalOps H := by
        simpa [X] using card_seqSetState_le (∅ : Finset (Fin (2 ^ w))) H
      have hX'card : X'.card ≤ totalOps H + b.length := by
        calc
          (X ∪ b.toFinset).card ≤ X.card + b.toFinset.card := Finset.card_union_le _ _
          _ ≤ totalOps H + b.length := Nat.add_le_add hXcard (List.toFinset_card_le b)
      have hmemB : (execSeqFrom D s.2.1 X (batchOps b)).1 = rB.1 :=
        execSeqFrom_mem_indep D s.2.1 X ∅ (batchOps b)
      have hsetB : (execSeqFrom D s.2.1 X (batchOps b)).2.1 = X' := by
        rw [execSeqFrom_setState, applyOps_batchOps]
      have hprB : (execSeqFrom D s.2.1 X (batchOps b)).2.2.2 = rB.2.2.2 :=
        execSeqFrom_probes_indep D s.2.1 X ∅ (batchOps b)
      have hsetS : applyOps ∅ s.1 = X := by
        rw [← execSeqFrom_setState D (zeroMem w S) ∅ s.1, hs.2.1]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hrc.2.2.2.2.2.2⟩
      · simp only [applyCleanBatch, execSeqFrom_append]
        rw [hs.1, hs.2.1, hmemB, hsetB]
        exact hrc.2.2.1
      · simp only [applyCleanBatch, execSeqFrom_append, seqSetState_append, seqSetState_cons,
          seqSetState_nil]
        rw [hs.1, hs.2.1, hmemB, hsetB]
        exact hrc.2.2.2.1
      · simp only [applyCleanBatch, execSeqFrom_append]
        rw [hs.1, hs.2.1, hs.2.2.1, hmemB, hsetB, hprB, hrc.2.2.2.2.1]
      · simp only [applyCleanBatch, IsDeleteFreeDistinct]
        rw [isDeleteFreeDistinctFrom_append, isDeleteFreeDistinctFrom_append, hsetS,
          applyOps_batchOps]
        exact ⟨hs.2.2.2.1,
          isDeleteFreeDistinctFrom_batchOps X b hb.2.1 (fun x hx => (hb.2.2 x hx).2),
          isDeleteFreeDistinctFrom_of_isOnlyLookups X' rC.1 hrc.1⟩
      · simp only [applyCleanBatch]
        rw [isValidSeqFrom_append, isValidSeqFrom_append, hsetS, applyOps_batchOps]
        exact ⟨hs.2.2.2.2.1,
          isValidSeqFrom_batchOps N X b (by omega),
          isValidSeqFrom_of_isOnlyLookups N X' rC.1 hrc.1 (by omega)⟩
      · change numInserts (s.1 ++ (batchOps b ++ rC.1)) = totalOps (H ++ [b])
        rw [numInserts_append, numInserts_append, numInserts_batchOps,
          numInserts_of_isOnlyLookups rC.1 hrc.1, hs.2.2.2.2.2.1, htot, add_zero]
      · change rC.2.2.1 + numLookups (s.1 ++ (batchOps b ++ rC.1)) = N
        rw [numLookups_append, numLookups_append, numLookups_batchOps,
          numLookups_of_isOnlyLookups rC.1 hrc.1, zero_add]
        have h1 := hs.2.2.2.2.2.2.1
        have h2 : rC.2.2.1 + rC.1.length = s.2.2.1 := hrc.2.1
        omega
      · change (L + 1) * numLookups (s.1 ++ (batchOps b ++ rC.1)) ≤
            s.2.2.2.1 + (rB.2.2.2 + rC.2.2.2)
        rw [numLookups_append, numLookups_append, numLookups_batchOps,
          numLookups_of_isOnlyLookups rC.1 hrc.1, zero_add, Nat.mul_add]
        have h1 := hs.2.2.2.2.2.2.2.1
        have h2 : (L + 1) * rC.1.length ≤ rC.2.2.2 := hrc.2.2.2.2.2.1
        omega

/-- **Unified amortized `CLEAN`-state reduction (for Theorem 1.1(b) and Corollary 1.2):**
reduces a write-capable data structure with asymmetric amortized cost `(tu, tq)` on delete-free
distinct-insertion sequences of length `m ∈ [N, 2N]` to a causal delete-free batch player over
depth-`≤ L` read-only trees with total Hamming budget `T' * N'`. -/
theorem amortized_clean_reduction
    {w S : ℕ} (N L N' : ℕ) (hN : 16 ≤ N) (_hL : 1 ≤ L) (_hN'1 : 1 ≤ N')
    (hN' : N' ≤ N - 1)
    (tu tq : ℝ) (htu0 : 0 ≤ tu) (_htq0 : 0 ≤ tq)
    (hSlow : tu * (N' : ℝ) + tq * (N : ℝ) < ((L + 1 : ℕ) : ℝ) * (N : ℝ))
    (T' : ℕ)
    (hCost : ∀ mu mq : ℕ, mu ≤ N' → mu + mq ≤ 2 * N - 2 →
      tu * (mu : ℝ) + tq * (mq : ℝ) ≤ (T' : ℝ) * (N' : ℝ))
    (D : MembershipStructure w S)
    (hD : ∀ seq : List (Op w),
      IsValidSeq N w seq → IsDeleteFreeDistinct seq →
      N ≤ seq.length → seq.length ≤ 2 * N →
      CorrectlyExecutesAsymmetric D seq tu tq) :
    let R : Fin (2 ^ w) → ROTree w S := fun x => extractROTree L (D.tree (.lookup x))
    ∃ (M₀ : Mem w S) (step : List (Batch w) → Mem w S × ℕ),
      (∀ x : Fin (2 ^ w), (R x).eval M₀ = false) ∧
      ∀ H : List (Batch w), IsValidBatchSeq Finset.univ ∅ N' H →
        (∀ i : ℕ, 1 ≤ i → i ≤ H.length →
          ∀ x : Fin (2 ^ w),
            (R x).eval (step (H.take i)).1 = decide (x ∈ seqSetState ∅ (H.take i))) ∧
        (∀ i : ℕ, 1 ≤ i → i ≤ H.length →
          hammingDist (if i = 1 then M₀ else (step (H.take (i - 1))).1)
            (step (H.take i)).1 ≤ (step (H.take i)).2) ∧
        ∑ i ∈ Finset.range H.length, (step (H.take (i + 1))).2 ≤ T' * N' := by
  intro R
  let M₀ : Mem w S := (runClean D L N []).2.1
  let step : List (Batch w) → Mem w S × ℕ := fun H =>
    let s := runClean D L N H
    (s.2.1, s.2.2.2.2)
  have hRemPos : ∀ H' : List (Batch w),
      IsValidBatchSeqFrom Finset.univ ∅ H' → totalOps H' ≤ N' →
      0 < (runClean D L N H').2.2.1 := by
    intro H' hvalid hops
    have hs := runClean_spec D L N H' hvalid (by omega)
    set s := runClean D L N H'
    by_contra hzero
    have hrem0 : s.2.2.1 = 0 := by omega
    have hnl : numLookups s.1 = N := by
      have := hs.2.2.2.2.2.2.1; omega
    have hni : numInserts s.1 = totalOps H' := hs.2.2.2.2.2.1
    have hlen : s.1.length = totalOps H' + N := by
      have := numInserts_add_numLookups_of_deleteFree ∅ s.1 hs.2.2.2.1
      omega
    have hval : IsValidSeq N w s.1 :=
      ⟨by intro hnil; simp [hnil] at hlen; omega, hs.2.2.2.2.1⟩
    have hcorr := hD s.1 hval hs.2.2.2.1 (by omega) (by omega)
    have htotLo : (((L + 1) * N : ℕ) : ℝ) ≤ (s.2.2.2.1 : ℝ) := by
      exact_mod_cast (show (L + 1) * N ≤ s.2.2.2.1 by rw [← hnl]; exact hs.2.2.2.2.2.2.2.1)
    have htotHi : (s.2.2.2.1 : ℝ) ≤ tu * (N' : ℝ) + tq * (N : ℝ) := by
      have h1 : (s.2.2.2.1 : ℝ) ≤ tu * (numInserts s.1 : ℝ) + tq * (numLookups s.1 : ℝ) := by
        simpa [hs.2.2.1] using hcorr.2
      have hniLe : (numInserts s.1 : ℝ) ≤ (N' : ℝ) := by rw [hni]; exact_mod_cast hops
      have hmul : tu * (numInserts s.1 : ℝ) ≤ tu * (N' : ℝ) :=
        mul_le_mul_of_nonneg_left hniLe htu0
      rw [hnl] at h1
      linarith
    have hcontra : ((L + 1 : ℕ) : ℝ) * (N : ℝ) ≤ tu * (N' : ℝ) + tq * (N : ℝ) := by
      have hlo' : ((L + 1 : ℕ) : ℝ) * (N : ℝ) ≤ (s.2.2.2.1 : ℝ) := by
        simpa [Nat.cast_mul] using htotLo
      exact le_trans hlo' htotHi
    linarith
  have hEval : ∀ H' : List (Batch w),
      IsValidBatchSeqFrom Finset.univ ∅ H' → totalOps H' ≤ N' →
      ∀ x : Fin (2 ^ w),
        (R x).eval (runClean D L N H').2.1 = decide (x ∈ seqSetState ∅ H') := by
    intro H' hvalid hops x
    have hs := runClean_spec D L N H' hvalid (by omega)
    have hpos := hRemPos H' hvalid hops
    set s := runClean D L N H'
    have hclean : (execTree s.2.1 (D.tree (.lookup x))).2.2 ≤ L :=
      hs.2.2.2.2.2.2.2.2 hpos x
    have hlenS : s.1.length ≤ 2 * N - 2 := by
      have h1 := numInserts_add_numLookups_of_deleteFree ∅ s.1 hs.2.2.2.1
      have h2 := hs.2.2.2.2.2.1
      have h3 := hs.2.2.2.2.2.2.1
      omega
    let pad : List (Op w) := Op.lookup x :: List.replicate (N - (s.1.length + 1)) (Op.lookup 0)
    have hpad : IsOnlyLookups pad := isOnlyLookups_replicate _ 0
    let seq : List (Op w) := s.1 ++ pad
    have hlenSeq : N ≤ seq.length ∧ seq.length ≤ 2 * N := by
      simp only [seq, pad, List.length_append, List.length_cons, List.length_replicate]
      omega
    have hsetS : applyOps ∅ s.1 = seqSetState ∅ H' := by
      rw [← execSeqFrom_setState D (zeroMem w S) ∅ s.1, hs.2.1]
    have hcardX : (seqSetState ∅ H').card ≤ N := by
      have hc := card_seqSetState_le (∅ : Finset (Fin (2 ^ w))) H'
      simp only [Finset.card_empty, zero_add] at hc
      omega
    have hval : IsValidSeq N w seq := by
      refine ⟨by intro hnil; simp [hnil] at hlenSeq; omega, ?_⟩
      rw [isValidSeqFrom_append, hsetS]
      exact ⟨hs.2.2.2.2.1, isValidSeqFrom_of_isOnlyLookups N _ pad hpad hcardX⟩
    have hdf : IsDeleteFreeDistinct seq := by
      simp only [seq, IsDeleteFreeDistinct]
      rw [isDeleteFreeDistinctFrom_append, hsetS]
      exact ⟨hs.2.2.2.1, isDeleteFreeDistinctFrom_of_isOnlyLookups _ pad hpad⟩
    have hcorr := hD seq hval hdf hlenSeq.1 hlenSeq.2
    have hout : (execTree s.2.1 (D.tree (.lookup x))).2.1 =
        decide (x ∈ seqSetState ∅ H') := by
      have h1 := hcorr.1
      rw [execSeqFrom_append] at h1
      simp only [pad, execSeqFrom, Bool.and_eq_true, beq_iff_eq] at h1
      rw [← hs.1, ← hs.2.1]
      exact h1.2.1
    rw [extractROTree_eval_of_probes_le L s.2.1 (D.tree (.lookup x)) hclean, hout]
  refine ⟨M₀, step, ?_, ?_⟩
  · intro x
    simpa [M₀] using hEval [] trivial (by simp) x
  · intro H hH
    refine ⟨?_, ?_, ?_⟩
    · intro i hi1 hi2 x
      exact hEval (H.take i)
        (IsValidBatchSeqFrom_prefix Finset.univ ∅ H i hH.2.2)
        (le_trans (totalOps_take_le H i) hH.2.1) x
    · intro i hi1 hi2
      have hprev : (if i = 1 then M₀ else (step (H.take (i - 1))).1) =
          (step (H.take (i - 1))).1 := by
        split_ifs with h
        · subst h; rfl
        · rfl
      rw [hprev]
      have hlt : i - 1 < H.length := by omega
      have htake : H.take i = H.take (i - 1) ++ [H[i - 1]] := by
        conv_lhs => rw [show i = (i - 1) + 1 by omega]
        exact List.take_succ_eq_append_getElem hlt
      rw [htake]
      simp only [step, runClean_append_singleton, applyCleanBatch]
      set sp := runClean D L N (H.take (i - 1))
      set rB := execSeqFrom D sp.2.1 ∅ (batchOps H[i - 1])
      set rC := cleanLoop D L sp.2.2.1 rB.1
      have h1 : hammingDist sp.2.1 rB.1 ≤ rB.2.2.2 :=
        hammingDist_execSeqFrom_le_probes D sp.2.1 ∅ (batchOps H[i - 1])
      have hrc := cleanLoop_spec D L sp.2.2.1 rB.1 ∅
      have h2 : hammingDist rB.1 rC.2.1 ≤ rC.2.2.2 := by
        rw [← hrc.2.2.1, ← hrc.2.2.2.2.1]
        exact hammingDist_execSeqFrom_le_probes D rB.1 ∅ rC.1
      exact le_trans (hammingDist_triangle sp.2.1 rB.1 rC.2.1) (Nat.add_le_add h1 h2)
    · have hsumEq : ∀ k : ℕ, k ≤ H.length →
          ∑ i ∈ Finset.range k, (step (H.take (i + 1))).2 +
            (runClean D L N []).2.2.2.1 =
          (runClean D L N (H.take k)).2.2.2.1 := by
        intro k hk
        induction k with
        | zero => simp
        | succ k ih =>
            have htake : H.take (k + 1) = H.take k ++ [H[k]] :=
              List.take_succ_eq_append_getElem (by omega)
            rw [Finset.sum_range_succ, htake]
            have hprev := ih (by omega)
            simp only [step, runClean_append_singleton] at hprev ⊢
            omega
      have hsumLe : ∑ i ∈ Finset.range H.length, (step (H.take (i + 1))).2 ≤
          (runClean D L N H).2.2.2.1 := by
        have h := hsumEq H.length (Nat.le_refl _)
        rw [List.take_length] at h
        omega
      have hs := runClean_spec D L N H hH.2.2 (by have := hH.2.1; omega)
      have hpos := hRemPos H hH.2.2 hH.2.1
      set s := runClean D L N H
      have hlenS : s.1.length ≤ 2 * N - 2 := by
        have h1 := numInserts_add_numLookups_of_deleteFree ∅ s.1 hs.2.2.2.1
        have h2 := hs.2.2.2.2.2.1
        have h3 := hs.2.2.2.2.2.2.1
        have h4 := hH.2.1
        omega
      let pad : List (Op w) := List.replicate (N - s.1.length) (Op.lookup 0)
      have hpad : IsOnlyLookups pad := isOnlyLookups_replicate _ 0
      let seq : List (Op w) := s.1 ++ pad
      have hlenSeq : N ≤ seq.length ∧ seq.length ≤ 2 * N - 2 := by
        simp only [seq, pad, List.length_append, List.length_replicate]
        omega
      have hsetS : applyOps ∅ s.1 = seqSetState ∅ H := by
        rw [← execSeqFrom_setState D (zeroMem w S) ∅ s.1, hs.2.1]
      have hcardX : (seqSetState ∅ H).card ≤ N := by
        have hc := card_seqSetState_le (∅ : Finset (Fin (2 ^ w))) H
        simp only [Finset.card_empty, zero_add] at hc
        have := hH.2.1
        omega
      have hval : IsValidSeq N w seq := by
        refine ⟨by intro hnil; simp [hnil] at hlenSeq; omega, ?_⟩
        rw [isValidSeqFrom_append, hsetS]
        exact ⟨hs.2.2.2.2.1, isValidSeqFrom_of_isOnlyLookups N _ pad hpad hcardX⟩
      have hdf : IsDeleteFreeDistinct seq := by
        simp only [seq, IsDeleteFreeDistinct]
        rw [isDeleteFreeDistinctFrom_append, hsetS]
        exact ⟨hs.2.2.2.1, isDeleteFreeDistinctFrom_of_isOnlyLookups _ pad hpad⟩
      have hcorr := hD seq hval hdf hlenSeq.1 (by omega)
      have hple : s.2.2.2.1 ≤ (execSeqFrom D (zeroMem w S) ∅ seq).2.2.2 := by
        rw [← hs.2.2.1]
        simp only [seq, execSeqFrom_append]
        exact Nat.le_add_right _ _
      have hmu : numInserts seq ≤ N' := by
        rw [numInserts_append, numInserts_of_isOnlyLookups pad hpad, add_zero, hs.2.2.2.2.2.1]
        exact hH.2.1
      have hsumCounts : numInserts seq + numLookups seq ≤ 2 * N - 2 := by
        rw [numInserts_add_numLookups_of_deleteFree ∅ seq hdf]
        exact hlenSeq.2
      have hcast : (s.2.2.2.1 : ℝ) ≤ ((T' * N' : ℕ) : ℝ) := by
        have h1 : (s.2.2.2.1 : ℝ) ≤ ((execSeqFrom D (zeroMem w S) ∅ seq).2.2.2 : ℝ) := by
          exact_mod_cast hple
        have h2 := hcorr.2
        have h3 := hCost (numInserts seq) (numLookups seq) hmu hsumCounts
        push_cast
        exact le_trans (le_trans h1 h2) h3
      exact le_trans hsumLe (by exact_mod_cast hcast)

/-- **Symmetric amortized `CLEAN`-state reduction (Lemma 2.3 / Corollary 1.2):**
direct specialization of `amortized_clean_reduction` to symmetric amortized cost `T ≥ 1`,
yielding `L = 2 * T`, `N' = N - 1`, and total Hamming budget `2 * T * (N - 1)`. -/
theorem symmetric_clean_reduction
    {w S : ℕ} (N T : ℕ) (hN : 16 ≤ N) (hT : 1 ≤ T)
    (D : MembershipStructure w S)
    (hD : ∀ seq : List (Op w),
      IsValidSeq N w seq → IsDeleteFreeDistinct seq →
      N ≤ seq.length → seq.length ≤ 2 * N →
      CorrectlyExecutesWithinAmortized D seq (T : ℝ)) :
    let R : Fin (2 ^ w) → ROTree w S := fun x => extractROTree (2 * T) (D.tree (.lookup x))
    ∃ (M₀ : Mem w S) (step : List (Batch w) → Mem w S × ℕ),
      (∀ x : Fin (2 ^ w), (R x).eval M₀ = false) ∧
      ∀ H : List (Batch w), IsValidBatchSeq Finset.univ ∅ (N - 1) H →
        (∀ i : ℕ, 1 ≤ i → i ≤ H.length →
          ∀ x : Fin (2 ^ w),
            (R x).eval (step (H.take i)).1 = decide (x ∈ seqSetState ∅ (H.take i))) ∧
        (∀ i : ℕ, 1 ≤ i → i ≤ H.length →
          hammingDist (if i = 1 then M₀ else (step (H.take (i - 1))).1)
            (step (H.take i)).1 ≤ (step (H.take i)).2) ∧
        ∑ i ∈ Finset.range H.length, (step (H.take (i + 1))).2 ≤ 2 * T * (N - 1) := by
  refine amortized_clean_reduction N (2 * T) (N - 1) hN (by omega) (by omega) (Nat.le_refl _)
    (T : ℝ) (T : ℝ) (Nat.cast_nonneg T) (Nat.cast_nonneg T) ?_ (2 * T) ?_ D ?_
  · have hnat : T * (N - 1) + T * N < (2 * T + 1) * N := by
      have : T * (N - 1) ≤ T * N := Nat.mul_le_mul_left T (Nat.sub_le N 1)
      calc
        T * (N - 1) + T * N ≤ T * N + T * N := Nat.add_le_add_right this _
        _ = 2 * T * N := by ring
        _ < 2 * T * N + N := Nat.lt_add_of_pos_right (by omega)
        _ = (2 * T + 1) * N := by ring
    exact_mod_cast hnat
  · intro mu mq _ hsum
    have hnat : T * mu + T * mq ≤ 2 * T * (N - 1) := by
      calc
        T * mu + T * mq = T * (mu + mq) := by ring
        _ ≤ T * (2 * N - 2) := Nat.mul_le_mul_left T hsum
        _ = 2 * T * (N - 1) := by
              rw [show 2 * N - 2 = 2 * (N - 1) by omega]; ring
    exact_mod_cast hnat
  · intro seq hval hdf hlo hhi
    have hc := hD seq hval hdf hlo hhi
    refine ⟨hc.1, ?_⟩
    have hlen : (seq.length : ℝ) = (numInserts seq : ℝ) + (numLookups seq : ℝ) := by
      exact_mod_cast (numInserts_add_numLookups_of_deleteFree ∅ seq hdf).symm
    have h := hc.2
    rw [hlen] at h
    linarith

/-! ## 6. `δ`-AMQ Clean-State Reductions -/

theorem allStepsDeltaValidFrom_head {w S : ℕ} {D : MembershipStructure w S} {δ : ℝ}
    {M : Mem w S} {X : Finset (Fin (2 ^ w))} {seq : List (Op w)}
    (h : allStepsDeltaValidFrom D δ M X seq) :
    IsDeltaValid D δ M X := by
  cases seq with
  | nil => exact h
  | cons _ _ => exact h.1

theorem allStepsDeltaValidFrom_append {w S : ℕ} (D : MembershipStructure w S) (δ : ℝ)
    (M : Mem w S) (X : Finset (Fin (2 ^ w))) (seq₁ seq₂ : List (Op w)) :
    allStepsDeltaValidFrom D δ M X (seq₁ ++ seq₂) →
      allStepsDeltaValidFrom D δ (execSeqFrom D M X seq₁).1 (applyOps X seq₁) seq₂ := by
  induction seq₁ generalizing M X with
  | nil =>
      intro h
      simpa [execSeqFrom, applyOps] using h
  | cons σ rest ih =>
      intro h
      exact ih (execTree M (D.tree σ)).1 (applyOp X σ) h.2

private lemma roTree_amq_valid_of_isDeltaValid {w S : ℕ} {D : MembershipStructure w S}
    {N L : ℕ} {δ : ℝ} {M : Mem w S} {X : Finset (Fin (2 ^ w))}
    (hN : 0 < N) (hXcard : X.card ≤ N)
    (hval : IsDeltaValid D δ M X)
    (hclean : ∀ x : Fin (2 ^ w), (execTree M (D.tree (.lookup x))).2.2 ≤ L) :
    let R : Fin (2 ^ w) → ROTree w S := fun x => extractROTree L (D.tree (.lookup x))
    (∀ x ∈ X, (R x).eval M = true) ∧
    (((Finset.univ.filter fun x : Fin (2 ^ w) => (R x).eval M = true).card : ℝ) ≤
      (1 + δ * (2 : ℝ) ^ w / (N : ℝ)) * (N : ℝ)) := by
  intro R
  have heq : ∀ x : Fin (2 ^ w), (R x).eval M = (execTree M (D.tree (.lookup x))).2.1 := fun x =>
    extractROTree_eval_of_probes_le L M (D.tree (.lookup x)) (hclean x)
  refine ⟨fun x hx => by rw [heq x]; exact hval.1 x hx, ?_⟩
  have hsub :
      (Finset.univ.filter fun x : Fin (2 ^ w) => (R x).eval M = true) ⊆
        X ∪ (Finset.univ.filter fun x : Fin (2 ^ w) =>
          x ∉ X ∧ (execTree M (D.tree (.lookup x))).2.1 = true) := by
    intro x hx
    rw [Finset.mem_filter] at hx
    rw [heq x] at hx
    by_cases hxX : x ∈ X
    · exact Finset.mem_union_left _ hxX
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxX, hx.2⟩)
  have hcard_nat :
      (Finset.univ.filter fun x : Fin (2 ^ w) => (R x).eval M = true).card ≤
        X.card + (Finset.univ.filter fun x : Fin (2 ^ w) =>
          x ∉ X ∧ (execTree M (D.tree (.lookup x))).2.1 = true).card :=
    le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
  have hcard_real :
      ((Finset.univ.filter fun x : Fin (2 ^ w) => (R x).eval M = true).card : ℝ) ≤
        (X.card : ℝ) + ((Finset.univ.filter fun x : Fin (2 ^ w) =>
          x ∉ X ∧ (execTree M (D.tree (.lookup x))).2.1 = true).card : ℝ) := by
    exact_mod_cast hcard_nat
  have hXN : (X.card : ℝ) ≤ (N : ℝ) := by exact_mod_cast hXcard
  have hNne : (N : ℝ) ≠ 0 := by positivity
  have hmul : (1 + δ * (2 : ℝ) ^ w / (N : ℝ)) * (N : ℝ) = (N : ℝ) + δ * (2 : ℝ) ^ w := by
    field_simp
  linarith [hval.2]

/-- **Worst-case query `δ`-AMQ reduction (for Theorem 1(a)):** reduces a `δ`-AMQ structure
with worst-case lookup probe count `≤ d` and amortized insert cost `tu` on trailing-lookup
sequences of length `N` to a causal delete-free batch player over depth-`≤ d` read-only trees
with false-positive factor `Λ₀ = 1 + δ * 2 ^ w / N`. -/
theorem worst_case_query_amq_reduction
    {w S : ℕ} (N d : ℕ) (hN : 16 ≤ N) (_hd : 1 ≤ d)
    (δ tu : ℝ) (_htu0 : 0 ≤ tu)
    (D : MembershipStructure w S)
    (hD : ∀ seq : List (Op w),
      IsValidSeq N w seq → IsTrailingLookupSeq seq → seq.length = N →
      CorrectlyExecutesDeltaAMQWorstCaseQuery D δ seq tu d) :
    let R : Fin (2 ^ w) → ROTree w S := fun x => extractROTree d (D.tree (.lookup x))
    let Λ₀ : ℝ := 1 + δ * (2 : ℝ) ^ w / (N : ℝ)
    ∃ (M₀ : Mem w S) (step : List (Batch w) → Mem w S × ℕ),
      (((Finset.univ.filter fun x : Fin (2 ^ w) => (R x).eval M₀ = true).card : ℝ) ≤
        Λ₀ * (N : ℝ)) ∧
      ∀ H : List (Batch w), IsValidBatchSeq Finset.univ ∅ (N - 1) H →
        (∀ i : ℕ, 1 ≤ i → i ≤ H.length →
          (∀ x ∈ seqSetState ∅ (H.take i), (R x).eval (step (H.take i)).1 = true) ∧
          (((Finset.univ.filter fun x : Fin (2 ^ w) =>
              (R x).eval (step (H.take i)).1 = true).card : ℝ) ≤ Λ₀ * (N : ℝ))) ∧
        (∀ i : ℕ, 1 ≤ i → i ≤ H.length →
          hammingDist (if i = 1 then M₀ else (step (H.take (i - 1))).1)
            (step (H.take i)).1 ≤ (step (H.take i)).2) ∧
        ∑ i ∈ Finset.range H.length, (step (H.take (i + 1))).2 ≤
          (Nat.ceil tu + 2 * d) * (N - 1) := by
  intro R Λ₀
  let M₀ : Mem w S := zeroMem w S
  let step : List (Batch w) → Mem w S × ℕ := fun H => runWCAux D M₀ 0 H
  refine ⟨M₀, step, ?_, ?_⟩
  · have hclean0 : ∀ x : Fin (2 ^ w), (execTree M₀ (D.tree (.lookup x))).2.2 ≤ d := by
      intro x
      let seq : List (Op w) := Op.lookup x :: List.replicate (N - 1) (Op.lookup 0)
      have hlkp : IsOnlyLookups seq := isOnlyLookups_replicate (N - 1) 0
      have hval : IsValidSeq N w seq :=
        ⟨List.cons_ne_nil _ _, isValidSeqFrom_of_isOnlyLookups N ∅ seq hlkp (by simp)⟩
      have htrail : IsTrailingLookupSeq seq :=
        isTrailingLookupFrom_of_isOnlyLookups ∅ seq hlkp
      have hlen : seq.length = N := by simp [seq]; omega
      exact (hD seq hval htrail hlen).2.1.1
    have hdv0 : IsDeltaValid D δ M₀ ∅ := by
      let seq : List (Op w) := List.replicate N (Op.lookup 0)
      have hlkp : IsOnlyLookups seq := isOnlyLookups_replicate N 0
      have hval : IsValidSeq N w seq :=
        ⟨by intro h; have := congrArg List.length h; simp [seq] at this; omega,
         isValidSeqFrom_of_isOnlyLookups N ∅ seq hlkp (by simp)⟩
      have htrail : IsTrailingLookupSeq seq :=
        isTrailingLookupFrom_of_isOnlyLookups ∅ seq hlkp
      have hlen : seq.length = N := by simp [seq]
      exact allStepsDeltaValidFrom_head (hD seq hval htrail hlen).1
    exact (roTree_amq_valid_of_isDeltaValid (by omega) (by simp) hdv0 hclean0).2
  · intro H hH
    refine ⟨?_, ?_, ?_⟩
    · intro i hi1 hi2
      let H' := H.take i
      have hH'valid : IsValidBatchSeqFrom Finset.univ ∅ H' :=
        IsValidBatchSeqFrom_prefix Finset.univ ∅ H i hH.2.2
      have hH'ops : totalOps H' ≤ N - 1 := le_trans (totalOps_take_le H i) hH.2.1
      let ops := allBatchOps H'
      have hopsLen : ops.length ≤ N - 1 := by simpa [ops, allBatchOps_length] using hH'ops
      have hcardX : (seqSetState ∅ H').card ≤ N := by
        have hc := card_seqSetState_le (∅ : Finset (Fin (2 ^ w))) H'
        simp only [Finset.card_empty, zero_add] at hc
        omega
      have hmem : (step H').1 = (execSeqFrom D M₀ ∅ ops).1 := runWCAux_mem_eq D M₀ 0 H'
      have hset : applyOps ∅ ops = seqSetState ∅ H' := applyOps_allBatchOps ∅ H'
      have hclean : ∀ x : Fin (2 ^ w), (execTree (step H').1 (D.tree (.lookup x))).2.2 ≤ d := by
        intro x
        let lkp : List (Op w) := Op.lookup x :: List.replicate (N - 1 - ops.length) (Op.lookup 0)
        have hlkp : IsOnlyLookups lkp := isOnlyLookups_replicate (N - 1 - ops.length) 0
        let seq : List (Op w) := ops ++ lkp
        have hlen : seq.length = N := by
          simp only [seq, lkp, List.length_append, List.length_cons, List.length_replicate]
          omega
        have hval : IsValidSeq N w seq := by
          refine ⟨by intro hnil; simp [hnil] at hlen; omega, ?_⟩
          rw [isValidSeqFrom_append, hset]
          exact ⟨isValidSeqFrom_allBatchOps N ∅ H' (by simp; omega),
            isValidSeqFrom_of_isOnlyLookups N (seqSetState ∅ H') lkp hlkp hcardX⟩
        have htrail : IsTrailingLookupSeq seq :=
          isTrailingLookupFrom_allBatchOps_append_lookups Finset.univ ∅ H' lkp hH'valid hlkp
        have h2 := (hD seq hval htrail hlen).2.1
        rw [allLookupsBoundedFrom_append D M₀ ∅ d ops lkp] at h2
        rw [hmem]
        exact h2.2.1
      have hdv : IsDeltaValid D δ (step H').1 (seqSetState ∅ H') := by
        let lkp : List (Op w) := List.replicate (N - ops.length) (Op.lookup 0)
        have hlkp : IsOnlyLookups lkp := isOnlyLookups_replicate (N - ops.length) 0
        let seq : List (Op w) := ops ++ lkp
        have hlen : seq.length = N := by
          simp only [seq, lkp, List.length_append, List.length_replicate]
          omega
        have hval : IsValidSeq N w seq := by
          refine ⟨by intro hnil; simp [hnil] at hlen; omega, ?_⟩
          rw [isValidSeqFrom_append, hset]
          exact ⟨isValidSeqFrom_allBatchOps N ∅ H' (by simp; omega),
            isValidSeqFrom_of_isOnlyLookups N (seqSetState ∅ H') lkp hlkp hcardX⟩
        have htrail : IsTrailingLookupSeq seq :=
          isTrailingLookupFrom_allBatchOps_append_lookups Finset.univ ∅ H' lkp hH'valid hlkp
        have h1 := allStepsDeltaValidFrom_append D δ M₀ ∅ ops lkp (hD seq hval htrail hlen).1
        rw [← hmem, hset] at h1
        exact allStepsDeltaValidFrom_head h1
      exact roTree_amq_valid_of_isDeltaValid (by omega) hcardX hdv hclean
    · intro i hi1 hi2
      have hprev : (if i = 1 then M₀ else (step (H.take (i - 1))).1) =
          (step (H.take (i - 1))).1 := by
        split_ifs with h
        · subst h; rfl
        · rfl
      rw [hprev]
      have hlt : i - 1 < H.length := by omega
      have htake : H.take i = H.take (i - 1) ++ [H[i - 1]] := by
        conv_lhs => rw [show i = (i - 1) + 1 by omega]
        exact List.take_succ_eq_append_getElem hlt
      rw [htake]
      change hammingDist (runWCAux D M₀ 0 (H.take (i - 1))).1
        (runWCAux D M₀ 0 (H.take (i - 1) ++ [H[i - 1]])).1 ≤
        (runWCAux D M₀ 0 (H.take (i - 1) ++ [H[i - 1]])).2
      rw [runWCAux_append]
      exact hammingDist_execSeqFrom_le_probes D (runWCAux D M₀ 0 (H.take (i - 1))).1 ∅
        (batchOps H[i - 1])
    · have hsumEq : ∀ k : ℕ, k ≤ H.length →
          ∑ i ∈ Finset.range k, (step (H.take (i + 1))).2 =
            (execSeqFrom D M₀ ∅ (allBatchOps (H.take k))).2.2.2 := by
        intro k hk
        induction k with
        | zero => simp [allBatchOps, execSeqFrom]
        | succ k ih =>
            rw [Finset.sum_range_succ, ih (by omega)]
            have htake : H.take (k + 1) = H.take k ++ [H[k]] :=
              List.take_succ_eq_append_getElem (by omega)
            rw [htake, allBatchOps_append, execSeqFrom_append]
            have hstep : (step (H.take k ++ [H[k]])).2 =
                (execSeqFrom D (execSeqFrom D M₀ ∅ (allBatchOps (H.take k))).1 ∅
                  (batchOps H[k])).2.2.2 := by
              change (runWCAux D M₀ 0 (H.take k ++ [H[k]])).2 = _
              rw [runWCAux_append]
              dsimp only
              rw [runWCAux_mem_eq]
              rfl
            rw [hstep]
            simp only [allBatchOps, List.append_nil]
            rw [execSeqFrom_probes_indep D
              (execSeqFrom D M₀ ∅ (allBatchOps (H.take k))).1 ∅
              (execSeqFrom D M₀ ∅ (allBatchOps (H.take k))).2.1 (batchOps H[k])]
      have htot := hsumEq H.length (Nat.le_refl _)
      rw [List.take_length] at htot
      rw [htot]
      let ops := allBatchOps H
      have hHops : totalOps H ≤ N - 1 := hH.2.1
      have hopsLen : ops.length ≤ N - 1 := by simpa [ops, allBatchOps_length] using hHops
      let lkp : List (Op w) := List.replicate (N - ops.length) (Op.lookup 0)
      have hlkp : IsOnlyLookups lkp := isOnlyLookups_replicate (N - ops.length) 0
      let seq : List (Op w) := ops ++ lkp
      have hlen : seq.length = N := by
        simp only [seq, lkp, List.length_append, List.length_replicate]
        omega
      have hcardX : (seqSetState ∅ H).card ≤ N := by
        have hc := card_seqSetState_le (∅ : Finset (Fin (2 ^ w))) H
        simp only [Finset.card_empty, zero_add] at hc
        omega
      have hval : IsValidSeq N w seq := by
        refine ⟨by intro hnil; simp [hnil] at hlen; omega, ?_⟩
        rw [isValidSeqFrom_append]
        refine ⟨isValidSeqFrom_allBatchOps N ∅ H (by simp; omega), ?_⟩
        rw [applyOps_allBatchOps]
        exact isValidSeqFrom_of_isOnlyLookups N (seqSetState ∅ H) lkp hlkp hcardX
      have htrail : IsTrailingLookupSeq seq :=
        isTrailingLookupFrom_allBatchOps_append_lookups Finset.univ ∅ H lkp hH.2.2 hlkp
      have hcorr := hD seq hval htrail hlen
      have hple : (execSeqFrom D M₀ ∅ ops).2.2.2 ≤ (execSeqFrom D M₀ ∅ seq).2.2.2 := by
        simp only [seq, execSeqFrom_append]
        exact Nat.le_add_right _ _
      have hni : numInserts seq = totalOps H := by
        simp [seq, ops, numInserts_append, numInserts_allBatchOps,
          numInserts_of_isOnlyLookups lkp hlkp]
      have hnl : numLookups seq = N - ops.length := by
        simp [seq, ops, lkp, numLookups_append, numLookups_allBatchOps,
          numLookups_of_isOnlyLookups lkp hlkp]
      have hcast : ((execSeqFrom D M₀ ∅ ops).2.2.2 : ℝ) ≤
          (((Nat.ceil tu + 2 * d) * (N - 1) : ℕ) : ℝ) := by
        have h1 : ((execSeqFrom D M₀ ∅ ops).2.2.2 : ℝ) ≤
            ((execSeqFrom D M₀ ∅ seq).2.2.2 : ℝ) := by exact_mod_cast hple
        have h2 : ((execSeqFrom D M₀ ∅ seq).2.2.2 : ℝ) ≤
            tu * (numInserts seq : ℝ) + (d : ℝ) * (numLookups seq : ℝ) := hcorr.2.2
        have htuLe : tu ≤ (Nat.ceil tu : ℝ) := Nat.le_ceil tu
        have hniLe : (numInserts seq : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by
          rw [hni]; exact_mod_cast hH.2.1
        have hnlLe : (numLookups seq : ℝ) ≤ ((2 * (N - 1) : ℕ) : ℝ) := by
          rw [hnl]; exact_mod_cast (show N - ops.length ≤ 2 * (N - 1) by omega)
        have hmul1 : tu * (numInserts seq : ℝ) ≤ (Nat.ceil tu : ℝ) * ((N - 1 : ℕ) : ℝ) :=
          mul_le_mul htuLe hniLe (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        have hmul2 : (d : ℝ) * (numLookups seq : ℝ) ≤
            (d : ℝ) * ((2 * (N - 1) : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hnlLe (Nat.cast_nonneg _)
        calc
          ((execSeqFrom D M₀ ∅ ops).2.2.2 : ℝ)
              ≤ tu * (numInserts seq : ℝ) + (d : ℝ) * (numLookups seq : ℝ) := le_trans h1 h2
          _ ≤ (Nat.ceil tu : ℝ) * ((N - 1 : ℕ) : ℝ) + (d : ℝ) * ((2 * (N - 1) : ℕ) : ℝ) :=
                add_le_add hmul1 hmul2
          _ = (((Nat.ceil tu + 2 * d) * (N - 1) : ℕ) : ℝ) := by
                push_cast; ring
      exact_mod_cast hcast

/-- **Unified amortized `CLEAN`-state `δ`-AMQ reduction (for Theorem 1(b) and Theorem 4(a)):**
reduces a write-capable `δ`-AMQ structure with asymmetric amortized cost `(tu, tq)` on
delete-free distinct-insertion sequences of length `m ∈ [N, 2N]` to a causal delete-free
batch player over depth-`≤ L` read-only trees with false-positive factor `Λ₀ = 1 + δ * 2^w / N`. -/
theorem amortized_clean_amq_reduction
    {w S : ℕ} (N L N' : ℕ) (hN : 16 ≤ N) (_hL : 1 ≤ L) (_hN'1 : 1 ≤ N')
    (hN' : N' ≤ N - 1)
    (δ tu tq : ℝ) (htu0 : 0 ≤ tu) (_htq0 : 0 ≤ tq)
    (hSlow : tu * (N' : ℝ) + tq * (N : ℝ) < ((L + 1 : ℕ) : ℝ) * (N : ℝ))
    (T' : ℕ)
    (hCost : ∀ mu mq : ℕ, mu ≤ N' → mu + mq ≤ 2 * N - 2 →
      tu * (mu : ℝ) + tq * (mq : ℝ) ≤ (T' : ℝ) * (N' : ℝ))
    (D : MembershipStructure w S)
    (hD : ∀ seq : List (Op w),
      IsValidSeq N w seq → IsDeleteFreeDistinct seq →
      N ≤ seq.length → seq.length ≤ 2 * N →
      CorrectlyExecutesDeltaAMQAsymmetric D δ seq tu tq) :
    let R : Fin (2 ^ w) → ROTree w S := fun x => extractROTree L (D.tree (.lookup x))
    let Λ₀ : ℝ := 1 + δ * (2 : ℝ) ^ w / (N : ℝ)
    ∃ (M₀ : Mem w S) (step : List (Batch w) → Mem w S × ℕ),
      (((Finset.univ.filter fun x : Fin (2 ^ w) => (R x).eval M₀ = true).card : ℝ) ≤
        Λ₀ * (N : ℝ)) ∧
      ∀ H : List (Batch w), IsValidBatchSeq Finset.univ ∅ N' H →
        (∀ i : ℕ, 1 ≤ i → i ≤ H.length →
          (∀ x ∈ seqSetState ∅ (H.take i), (R x).eval (step (H.take i)).1 = true) ∧
          (((Finset.univ.filter fun x : Fin (2 ^ w) =>
              (R x).eval (step (H.take i)).1 = true).card : ℝ) ≤ Λ₀ * (N : ℝ))) ∧
        (∀ i : ℕ, 1 ≤ i → i ≤ H.length →
          hammingDist (if i = 1 then M₀ else (step (H.take (i - 1))).1)
            (step (H.take i)).1 ≤ (step (H.take i)).2) ∧
        ∑ i ∈ Finset.range H.length, (step (H.take (i + 1))).2 ≤ T' * N' := by
  intro R Λ₀
  let M₀ : Mem w S := (runClean D L N []).2.1
  let step : List (Batch w) → Mem w S × ℕ := fun H =>
    let s := runClean D L N H
    (s.2.1, s.2.2.2.2)
  have hRemPos : ∀ H' : List (Batch w),
      IsValidBatchSeqFrom Finset.univ ∅ H' → totalOps H' ≤ N' →
      0 < (runClean D L N H').2.2.1 := by
    intro H' hvalid hops
    have hs := runClean_spec D L N H' hvalid (by omega)
    set s := runClean D L N H'
    by_contra hzero
    have hrem0 : s.2.2.1 = 0 := by omega
    have hnl : numLookups s.1 = N := by
      have := hs.2.2.2.2.2.2.1; omega
    have hni : numInserts s.1 = totalOps H' := hs.2.2.2.2.2.1
    have hlen : s.1.length = totalOps H' + N := by
      have := numInserts_add_numLookups_of_deleteFree ∅ s.1 hs.2.2.2.1
      omega
    have hval : IsValidSeq N w s.1 :=
      ⟨by intro hnil; simp [hnil] at hlen; omega, hs.2.2.2.2.1⟩
    have hcorr := hD s.1 hval hs.2.2.2.1 (by omega) (by omega)
    have htotLo : (((L + 1) * N : ℕ) : ℝ) ≤ (s.2.2.2.1 : ℝ) := by
      exact_mod_cast (show (L + 1) * N ≤ s.2.2.2.1 by rw [← hnl]; exact hs.2.2.2.2.2.2.2.1)
    have htotHi : (s.2.2.2.1 : ℝ) ≤ tu * (N' : ℝ) + tq * (N : ℝ) := by
      have h1 : (s.2.2.2.1 : ℝ) ≤ tu * (numInserts s.1 : ℝ) + tq * (numLookups s.1 : ℝ) := by
        simpa [hs.2.2.1] using hcorr.2
      have hniLe : (numInserts s.1 : ℝ) ≤ (N' : ℝ) := by rw [hni]; exact_mod_cast hops
      have hmul : tu * (numInserts s.1 : ℝ) ≤ tu * (N' : ℝ) :=
        mul_le_mul_of_nonneg_left hniLe htu0
      rw [hnl] at h1
      linarith
    have hcontra : ((L + 1 : ℕ) : ℝ) * (N : ℝ) ≤ tu * (N' : ℝ) + tq * (N : ℝ) := by
      have hlo' : ((L + 1 : ℕ) : ℝ) * (N : ℝ) ≤ (s.2.2.2.1 : ℝ) := by
        simpa [Nat.cast_mul] using htotLo
      exact le_trans hlo' htotHi
    linarith
  have hAMQValid : ∀ H' : List (Batch w),
      IsValidBatchSeqFrom Finset.univ ∅ H' → totalOps H' ≤ N' →
      (∀ x ∈ seqSetState ∅ H', (R x).eval (runClean D L N H').2.1 = true) ∧
      (((Finset.univ.filter fun x : Fin (2 ^ w) =>
          (R x).eval (runClean D L N H').2.1 = true).card : ℝ) ≤ Λ₀ * (N : ℝ)) := by
    intro H' hvalid hops
    have hs := runClean_spec D L N H' hvalid (by omega)
    have hpos := hRemPos H' hvalid hops
    set s := runClean D L N H'
    have hclean : ∀ x : Fin (2 ^ w), (execTree s.2.1 (D.tree (.lookup x))).2.2 ≤ L :=
      hs.2.2.2.2.2.2.2.2 hpos
    have hlenS : s.1.length ≤ 2 * N - 2 := by
      have h1 := numInserts_add_numLookups_of_deleteFree ∅ s.1 hs.2.2.2.1
      have h2 := hs.2.2.2.2.2.1
      have h3 := hs.2.2.2.2.2.2.1
      omega
    let pad : List (Op w) := List.replicate (N - s.1.length) (Op.lookup 0)
    have hpad : IsOnlyLookups pad := isOnlyLookups_replicate _ 0
    let seq : List (Op w) := s.1 ++ pad
    have hlenSeq : N ≤ seq.length ∧ seq.length ≤ 2 * N := by
      simp only [seq, pad, List.length_append, List.length_replicate]
      omega
    have hsetS : applyOps ∅ s.1 = seqSetState ∅ H' := by
      rw [← execSeqFrom_setState D (zeroMem w S) ∅ s.1, hs.2.1]
    have hcardX : (seqSetState ∅ H').card ≤ N := by
      have hc := card_seqSetState_le (∅ : Finset (Fin (2 ^ w))) H'
      simp only [Finset.card_empty, zero_add] at hc
      omega
    have hval : IsValidSeq N w seq := by
      refine ⟨by intro hnil; simp [hnil] at hlenSeq; omega, ?_⟩
      rw [isValidSeqFrom_append, hsetS]
      exact ⟨hs.2.2.2.2.1, isValidSeqFrom_of_isOnlyLookups N _ pad hpad hcardX⟩
    have hdf : IsDeleteFreeDistinct seq := by
      simp only [seq, IsDeleteFreeDistinct]
      rw [isDeleteFreeDistinctFrom_append, hsetS]
      exact ⟨hs.2.2.2.1, isDeleteFreeDistinctFrom_of_isOnlyLookups _ pad hpad⟩
    have hcorr := hD seq hval hdf hlenSeq.1 hlenSeq.2
    have hdv : IsDeltaValid D δ s.2.1 (seqSetState ∅ H') := by
      have h1 := allStepsDeltaValidFrom_append D δ (zeroMem w S) ∅ s.1 pad hcorr.1
      rw [hs.1, hsetS] at h1
      exact allStepsDeltaValidFrom_head h1
    exact roTree_amq_valid_of_isDeltaValid (by omega) hcardX hdv hclean
  refine ⟨M₀, step, ?_, ?_⟩
  · exact (hAMQValid [] trivial (by simp)).2
  · intro H hH
    refine ⟨?_, ?_, ?_⟩
    · intro i hi1 hi2
      exact hAMQValid (H.take i)
        (IsValidBatchSeqFrom_prefix Finset.univ ∅ H i hH.2.2)
        (le_trans (totalOps_take_le H i) hH.2.1)
    · intro i hi1 hi2
      have hprev : (if i = 1 then M₀ else (step (H.take (i - 1))).1) =
          (step (H.take (i - 1))).1 := by
        split_ifs with h
        · subst h; rfl
        · rfl
      rw [hprev]
      have hlt : i - 1 < H.length := by omega
      have htake : H.take i = H.take (i - 1) ++ [H[i - 1]] := by
        conv_lhs => rw [show i = (i - 1) + 1 by omega]
        exact List.take_succ_eq_append_getElem hlt
      rw [htake]
      simp only [step, runClean_append_singleton, applyCleanBatch]
      set sp := runClean D L N (H.take (i - 1))
      set rB := execSeqFrom D sp.2.1 ∅ (batchOps H[i - 1])
      set rC := cleanLoop D L sp.2.2.1 rB.1
      have h1 : hammingDist sp.2.1 rB.1 ≤ rB.2.2.2 :=
        hammingDist_execSeqFrom_le_probes D sp.2.1 ∅ (batchOps H[i - 1])
      have hrc := cleanLoop_spec D L sp.2.2.1 rB.1 ∅
      have h2 : hammingDist rB.1 rC.2.1 ≤ rC.2.2.2 := by
        rw [← hrc.2.2.1, ← hrc.2.2.2.2.1]
        exact hammingDist_execSeqFrom_le_probes D rB.1 ∅ rC.1
      exact le_trans (hammingDist_triangle sp.2.1 rB.1 rC.2.1) (Nat.add_le_add h1 h2)
    · have hsumEq : ∀ k : ℕ, k ≤ H.length →
          ∑ i ∈ Finset.range k, (step (H.take (i + 1))).2 +
            (runClean D L N []).2.2.2.1 =
          (runClean D L N (H.take k)).2.2.2.1 := by
        intro k hk
        induction k with
        | zero => simp
        | succ k ih =>
            have htake : H.take (k + 1) = H.take k ++ [H[k]] :=
              List.take_succ_eq_append_getElem (by omega)
            rw [Finset.sum_range_succ, htake]
            have hprev := ih (by omega)
            simp only [step, runClean_append_singleton] at hprev ⊢
            omega
      have hsumLe : ∑ i ∈ Finset.range H.length, (step (H.take (i + 1))).2 ≤
          (runClean D L N H).2.2.2.1 := by
        have h := hsumEq H.length (Nat.le_refl _)
        rw [List.take_length] at h
        omega
      have hs := runClean_spec D L N H hH.2.2 (by have := hH.2.1; omega)
      have hpos := hRemPos H hH.2.2 hH.2.1
      set s := runClean D L N H
      have hlenS : s.1.length ≤ 2 * N - 2 := by
        have h1 := numInserts_add_numLookups_of_deleteFree ∅ s.1 hs.2.2.2.1
        have h2 := hs.2.2.2.2.2.1
        have h3 := hs.2.2.2.2.2.2.1
        have h4 := hH.2.1
        omega
      let pad : List (Op w) := List.replicate (N - s.1.length) (Op.lookup 0)
      have hpad : IsOnlyLookups pad := isOnlyLookups_replicate _ 0
      let seq : List (Op w) := s.1 ++ pad
      have hlenSeq : N ≤ seq.length ∧ seq.length ≤ 2 * N - 2 := by
        simp only [seq, pad, List.length_append, List.length_replicate]
        omega
      have hsetS : applyOps ∅ s.1 = seqSetState ∅ H := by
        rw [← execSeqFrom_setState D (zeroMem w S) ∅ s.1, hs.2.1]
      have hcardX : (seqSetState ∅ H).card ≤ N := by
        have hc := card_seqSetState_le (∅ : Finset (Fin (2 ^ w))) H
        simp only [Finset.card_empty, zero_add] at hc
        have := hH.2.1
        omega
      have hval : IsValidSeq N w seq := by
        refine ⟨by intro hnil; simp [hnil] at hlenSeq; omega, ?_⟩
        rw [isValidSeqFrom_append, hsetS]
        exact ⟨hs.2.2.2.2.1, isValidSeqFrom_of_isOnlyLookups N _ pad hpad hcardX⟩
      have hdf : IsDeleteFreeDistinct seq := by
        simp only [seq, IsDeleteFreeDistinct]
        rw [isDeleteFreeDistinctFrom_append, hsetS]
        exact ⟨hs.2.2.2.1, isDeleteFreeDistinctFrom_of_isOnlyLookups _ pad hpad⟩
      have hcorr := hD seq hval hdf hlenSeq.1 (by omega)
      have hple : s.2.2.2.1 ≤ (execSeqFrom D (zeroMem w S) ∅ seq).2.2.2 := by
        rw [← hs.2.2.1]
        simp only [seq, execSeqFrom_append]
        exact Nat.le_add_right _ _
      have hmu : numInserts seq ≤ N' := by
        rw [numInserts_append, numInserts_of_isOnlyLookups pad hpad, add_zero, hs.2.2.2.2.2.1]
        exact hH.2.1
      have hsumCounts : numInserts seq + numLookups seq ≤ 2 * N - 2 := by
        rw [numInserts_add_numLookups_of_deleteFree ∅ seq hdf]
        exact hlenSeq.2
      have hcast : (s.2.2.2.1 : ℝ) ≤ ((T' * N' : ℕ) : ℝ) := by
        have h1 : (s.2.2.2.1 : ℝ) ≤ ((execSeqFrom D (zeroMem w S) ∅ seq).2.2.2 : ℝ) := by
          exact_mod_cast hple
        have h2 := hcorr.2
        have h3 := hCost (numInserts seq) (numLookups seq) hmu hsumCounts
        push_cast
        exact le_trans (le_trans h1 h2) h3
      exact le_trans hsumLe (by exact_mod_cast hcast)

/-- **Symmetric amortized `CLEAN`-state `δ`-AMQ reduction.** -/
theorem symmetric_clean_amq_reduction
    {w S : ℕ} (N T : ℕ) (hN : 16 ≤ N) (hT : 1 ≤ T) (δ : ℝ)
    (D : MembershipStructure w S)
    (hD : ∀ seq : List (Op w),
      IsValidSeq N w seq → IsDeleteFreeDistinct seq →
      N ≤ seq.length → seq.length ≤ 2 * N →
      CorrectlyExecutesDeltaAMQWithinAmortized D δ seq (T : ℝ)) :
    let R : Fin (2 ^ w) → ROTree w S := fun x => extractROTree (2 * T) (D.tree (.lookup x))
    let Λ₀ : ℝ := 1 + δ * (2 : ℝ) ^ w / (N : ℝ)
    ∃ (M₀ : Mem w S) (step : List (Batch w) → Mem w S × ℕ),
      (((Finset.univ.filter fun x : Fin (2 ^ w) => (R x).eval M₀ = true).card : ℝ) ≤
        Λ₀ * (N : ℝ)) ∧
      ∀ H : List (Batch w), IsValidBatchSeq Finset.univ ∅ (N - 1) H →
        (∀ i : ℕ, 1 ≤ i → i ≤ H.length →
          (∀ x ∈ seqSetState ∅ (H.take i), (R x).eval (step (H.take i)).1 = true) ∧
          (((Finset.univ.filter fun x : Fin (2 ^ w) =>
              (R x).eval (step (H.take i)).1 = true).card : ℝ) ≤ Λ₀ * (N : ℝ))) ∧
        (∀ i : ℕ, 1 ≤ i → i ≤ H.length →
          hammingDist (if i = 1 then M₀ else (step (H.take (i - 1))).1)
            (step (H.take i)).1 ≤ (step (H.take i)).2) ∧
        ∑ i ∈ Finset.range H.length, (step (H.take (i + 1))).2 ≤ 2 * T * (N - 1) := by
  refine amortized_clean_amq_reduction N (2 * T) (N - 1) hN (by omega) (by omega) (Nat.le_refl _)
    δ (T : ℝ) (T : ℝ) (Nat.cast_nonneg T) (Nat.cast_nonneg T) ?_ (2 * T) ?_ D ?_
  · have hnat : T * (N - 1) + T * N < (2 * T + 1) * N := by
      have : T * (N - 1) ≤ T * N := Nat.mul_le_mul_left T (Nat.sub_le N 1)
      calc
        T * (N - 1) + T * N ≤ T * N + T * N := Nat.add_le_add_right this _
        _ = 2 * T * N := by ring
        _ < 2 * T * N + N := Nat.lt_add_of_pos_right (by omega)
        _ = (2 * T + 1) * N := by ring
    exact_mod_cast hnat
  · intro mu mq _ hsum
    have hnat : T * mu + T * mq ≤ 2 * T * (N - 1) := by
      calc
        T * mu + T * mq = T * (mu + mq) := by ring
        _ ≤ T * (2 * N - 2) := Nat.mul_le_mul_left T hsum
        _ = 2 * T * (N - 1) := by
              rw [show 2 * N - 2 = 2 * (N - 1) by omega]; ring
    exact_mod_cast hnat
  · intro seq hval hdf hlo hhi
    have hc := hD seq hval hdf hlo hhi
    refine ⟨hc.1, ?_⟩
    have hlen : (seq.length : ℝ) = (numInserts seq : ℝ) + (numLookups seq : ℝ) := by
      exact_mod_cast (numInserts_add_numLookups_of_deleteFree ∅ seq hdf).symm
    have h := hc.2
    rw [hlen] at h
    linarith

end CellProbeMembership.Internal
