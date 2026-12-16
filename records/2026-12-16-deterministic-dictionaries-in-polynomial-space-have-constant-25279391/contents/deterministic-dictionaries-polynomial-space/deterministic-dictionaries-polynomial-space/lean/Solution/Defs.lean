import Mathlib

/-!
# Superconstant Amortized Cell-Probe Lower Bound for Linear-Space Deterministic Dynamic Membership

Minimal, self-contained formalization of the problem statement (`PROBLEM.md`) and
quantitative asymmetric / symmetric lower-bound theorems (zero proof helpers).
-/

namespace CellProbeMembership.Internal

/-- A word-length function `w : ℕ → ℕ` (evaluated on `N ≥ 16`) is admissible if:
1. `w(N) ≥ ⌈log₂ N⌉ + 2` for every `N ≥ 16`;
2. `(w(N) - log₂ N) / log₂(log₂ N) → +∞` as `N → ∞`; and
3. `log₂(w(N)) / log₂ N → 0` as `N → ∞`. -/
def IsAdmissible (w : ℕ → ℕ) : Prop :=
  (∀ N : ℕ, 16 ≤ N → Nat.ceil (Real.logb 2 (N : ℝ)) + 2 ≤ w N) ∧
  Filter.Tendsto
    (fun N : ℕ =>
      ((w N : ℝ) - Real.logb 2 (N : ℝ)) / Real.logb 2 (Real.logb 2 (N : ℝ)))
    Filter.atTop Filter.atTop ∧
  Filter.Tendsto
    (fun N : ℕ => Real.logb 2 (w N : ℝ) / Real.logb 2 (N : ℝ))
    Filter.atTop (nhds 0)

/-- An operation `(op, x) ∈ {0, 1, 2} × U_w`, where `U_w = Fin (2 ^ w)`. -/
inductive Op (w : ℕ) where
  | lookup (x : Fin (2 ^ w))
  | insert (x : Fin (2 ^ w))
  | delete (x : Fin (2 ^ w))
  deriving DecidableEq, Repr

/-- Set-state transition for a single operation. -/
def applyOp {w : ℕ} (X : Finset (Fin (2 ^ w))) : Op w → Finset (Fin (2 ^ w))
  | .lookup _ => X
  | .insert x => insert x X
  | .delete x => X.erase x

/-- Inductive validity check starting from set state `X`: every subsequent set state
has cardinality at most `N`. -/
def IsValidSeqFrom {w : ℕ} (N : ℕ) (X : Finset (Fin (2 ^ w))) : List (Op w) → Prop
  | [] => True
  | σ :: rest =>
      let X' := applyOp X σ
      X'.card ≤ N ∧ IsValidSeqFrom N X' rest

/-- A valid `(N, w)`-operation sequence is nonempty (`m ≥ 1`) and keeps `|X_t| ≤ N`
at every step `t ∈ {1, ..., m}` starting from `X₀ = ∅`. -/
def IsValidSeq (N w : ℕ) (seq : List (Op w)) : Prop :=
  seq ≠ [] ∧ IsValidSeqFrom N ∅ seq

/-- Inductive predicate for delete-free sequences with pairwise-distinct insertions
starting from set state `X`. -/
def IsDeleteFreeDistinctFrom {w : ℕ} (X : Finset (Fin (2 ^ w))) : List (Op w) → Prop
  | [] => True
  | .lookup _ :: rest => IsDeleteFreeDistinctFrom X rest
  | .insert x :: rest => x ∉ X ∧ IsDeleteFreeDistinctFrom (insert x X) rest
  | .delete _ :: _ => False

/-- Delete-free operation sequence in which every `insert x` adds a fresh element `x ∉ X_{t-1}`. -/
def IsDeleteFreeDistinct {w : ℕ} (seq : List (Op w)) : Prop :=
  IsDeleteFreeDistinctFrom ∅ seq

/-- Predicate that every operation in a list is a `lookup`. -/
def IsOnlyLookups {w : ℕ} : List (Op w) → Prop
  | [] => True
  | .lookup _ :: rest => IsOnlyLookups rest
  | _ :: _ => False

/-- Inductive predicate that all `insert`s precede all `lookup`s, with no `delete`s
and pairwise-distinct insertions starting from `X`. -/
def IsTrailingLookupFrom {w : ℕ} (X : Finset (Fin (2 ^ w))) : List (Op w) → Prop
  | [] => True
  | .insert x :: rest => x ∉ X ∧ IsTrailingLookupFrom (insert x X) rest
  | .lookup _ :: rest => IsOnlyLookups rest
  | .delete _ :: _ => False

/-- Sequence consisting of pairwise-distinct `insert`s followed only by `lookup`s (zero `delete`s). -/
def IsTrailingLookupSeq {w : ℕ} (seq : List (Op w)) : Prop :=
  IsTrailingLookupFrom ∅ seq

/-- Memory state storing `S` words of `w` bits each. -/
abbrev Mem (w S : ℕ) := Fin S → Fin (2 ^ w)

/-- All-zero initial memory state `M^(0) ≡ 0`. -/
def zeroMem (w S : ℕ) : Mem w S := fun _ => 0

/-- Pointwise memory update `M[a ↦ v]`. -/
def updateMem {w S : ℕ} (M : Mem w S) (a : Fin S) (v : Fin (2 ^ w)) : Mem w S :=
  fun a' => if a' = a then v else M a'

/-- Finite rooted deterministic adaptive read/write decision tree over `[S]` and `U_w`. -/
inductive DecisionTree (w S : ℕ) where
  | halt (y : Bool)
  | read (a : Fin S) (next : Fin (2 ^ w) → DecisionTree w S)
  | write (a : Fin S) (v : Fin (2 ^ w)) (next : DecisionTree w S)

/-- A deterministic cell-probe membership structure with parameters `(N, w, S)` assigns
a decision tree to every operation. -/
structure MembershipStructure (w S : ℕ) where
  tree : Op w → DecisionTree w S

/-- Execute a decision tree from memory state `M`, returning `(M', y, p)` where `M'` is
the post-operation memory, `y` is the output bit, and `p` is the total number of internal
`READ` and `WRITE` nodes traversed. -/
def execTree {w S : ℕ} (M : Mem w S) : DecisionTree w S → Mem w S × Bool × ℕ
  | .halt y => (M, y, 0)
  | .read a next =>
      let res := execTree M (next (M a))
      (res.1, res.2.1, res.2.2 + 1)
  | .write a v next =>
      let res := execTree (updateMem M a v) next
      (res.1, res.2.1, res.2.2 + 1)

/-- Sequentially execute an operation list from `(M, X)`, returning
`(M_final, X_final, allLookupsCorrect, totalProbes)`. -/
def execSeqFrom {w S : ℕ} (D : MembershipStructure w S)
    (M : Mem w S) (X : Finset (Fin (2 ^ w))) :
    List (Op w) → Mem w S × Finset (Fin (2 ^ w)) × Bool × ℕ
  | [] => (M, X, true, 0)
  | σ :: rest =>
      let r1 := execTree M (D.tree σ)
      let stepOk : Bool :=
        match σ with
        | .lookup x => (r1.2.1 == decide (x ∈ X))
        | _ => true
      let r2 := execSeqFrom D r1.1 (applyOp X σ) rest
      (r2.1, r2.2.1, stepOk && r2.2.2.1, r1.2.2 + r2.2.2.2)

/-- Predicate that every `lookup` executed along `seq` from memory `M` uses at most `d` probes. -/
def allLookupsBoundedFrom {w S : ℕ} (D : MembershipStructure w S)
    (M : Mem w S) (d : ℕ) : List (Op w) → Prop
  | [] => True
  | σ :: rest =>
      let r1 := execTree M (D.tree σ)
      (match σ with | .lookup _ => r1.2.2 ≤ d | _ => True) ∧
      allLookupsBoundedFrom D r1.1 d rest

/-- Number of `insert` operations in `seq`. -/
def numInserts {w : ℕ} (seq : List (Op w)) : ℕ :=
  seq.countP fun | .insert _ => true | _ => false

/-- Number of `lookup` operations in `seq`. -/
def numLookups {w : ℕ} (seq : List (Op w)) : ℕ :=
  seq.countP fun | .lookup _ => true | _ => false

/-- `D` correctly executes `seq` within symmetric amortized probe cost `T`
(exact definition from `PROBLEM.md`). -/
def CorrectlyExecutesWithinAmortized {w S : ℕ} (D : MembershipStructure w S)
    (seq : List (Op w)) (T : ℝ) : Prop :=
  let res := execSeqFrom D (zeroMem w S) ∅ seq
  res.2.2.1 = true ∧ (res.2.2.2 : ℝ) ≤ T * (seq.length : ℝ)

/-- `D` correctly executes `seq` within asymmetric amortized probe costs `(tu, tq)`. -/
def CorrectlyExecutesAsymmetric {w S : ℕ} (D : MembershipStructure w S)
    (seq : List (Op w)) (tu tq : ℝ) : Prop :=
  let res := execSeqFrom D (zeroMem w S) ∅ seq
  res.2.2.1 = true ∧
    (res.2.2.2 : ℝ) ≤ tu * (numInserts seq : ℝ) + tq * (numLookups seq : ℝ)

/-- `D` correctly executes `seq` with worst-case lookup probe count `≤ d` and
total probes `≤ tu * numInserts + d * numLookups`. -/
def CorrectlyExecutesWorstCaseQuery {w S : ℕ} (D : MembershipStructure w S)
    (seq : List (Op w)) (tu : ℝ) (d : ℕ) : Prop :=
  let res := execSeqFrom D (zeroMem w S) ∅ seq
  res.2.2.1 = true ∧
    allLookupsBoundedFrom D (zeroMem w S) d seq ∧
    (res.2.2.2 : ℝ) ≤ tu * (numInserts seq : ℝ) + (d : ℝ) * (numLookups seq : ℝ)

/-- `D` is `δ`-valid for set `X` on memory `M`: zero false negatives on `X`, and at most
`δ * 2 ^ w` false positives outside `X`. -/
def IsDeltaValid {w S : ℕ} (D : MembershipStructure w S) (δ : ℝ)
    (M : Mem w S) (X : Finset (Fin (2 ^ w))) : Prop :=
  (∀ x ∈ X, (execTree M (D.tree (.lookup x))).2.1 = true) ∧
  (((Finset.univ.filter fun x : Fin (2 ^ w) =>
      x ∉ X ∧ (execTree M (D.tree (.lookup x))).2.1 = true).card : ℝ) ≤ δ * (2 : ℝ) ^ w)

/-- `D` maintains `δ`-validity at every step `t ∈ {0, 1, ..., seq.length}` starting from `(M, X)`. -/
def allStepsDeltaValidFrom {w S : ℕ} (D : MembershipStructure w S) (δ : ℝ)
    (M : Mem w S) (X : Finset (Fin (2 ^ w))) : List (Op w) → Prop
  | [] => IsDeltaValid D δ M X
  | σ :: rest =>
      IsDeltaValid D δ M X ∧
        allStepsDeltaValidFrom D δ (execTree M (D.tree σ)).1 (applyOp X σ) rest

/-- `D` maintains `δ`-AMQ validity at every step of `seq` with worst-case lookup probes `≤ d`
and total probes `≤ tu * numInserts + d * numLookups`. -/
def CorrectlyExecutesDeltaAMQWorstCaseQuery {w S : ℕ} (D : MembershipStructure w S) (δ : ℝ)
    (seq : List (Op w)) (tu : ℝ) (d : ℕ) : Prop :=
  let res := execSeqFrom D (zeroMem w S) ∅ seq
  allStepsDeltaValidFrom D δ (zeroMem w S) ∅ seq ∧
    allLookupsBoundedFrom D (zeroMem w S) d seq ∧
    (res.2.2.2 : ℝ) ≤ tu * (numInserts seq : ℝ) + (d : ℝ) * (numLookups seq : ℝ)

/-- `D` maintains `δ`-AMQ validity at every step of `seq` within asymmetric amortized probe costs
`(tu, tq)`. -/
def CorrectlyExecutesDeltaAMQAsymmetric {w S : ℕ} (D : MembershipStructure w S) (δ : ℝ)
    (seq : List (Op w)) (tu tq : ℝ) : Prop :=
  let res := execSeqFrom D (zeroMem w S) ∅ seq
  allStepsDeltaValidFrom D δ (zeroMem w S) ∅ seq ∧
    (res.2.2.2 : ℝ) ≤ tu * (numInserts seq : ℝ) + tq * (numLookups seq : ℝ)

/-- `D` maintains `δ`-AMQ validity at every step of `seq` within symmetric amortized probe cost `T`. -/
def CorrectlyExecutesDeltaAMQWithinAmortized {w S : ℕ} (D : MembershipStructure w S) (δ : ℝ)
    (seq : List (Op w)) (T : ℝ) : Prop :=
  let res := execSeqFrom D (zeroMem w S) ∅ seq
  allStepsDeltaValidFrom D δ (zeroMem w S) ∅ seq ∧
    (res.2.2.2 : ℝ) ≤ T * (seq.length : ℝ)

/-- Recursive cache and batch-count exponents `(d(L, a, b), e(L, a, b))`. -/
def recParams : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, a, b => (a + b + 2, 1)
  | L + 1, a, b =>
      let out := recParams L (a + 1) (b + 1)
      let dOut := out.1
      let eOut := out.2
      let rExp := dOut + a + 3
      let bIn := rExp + max (dOut + 3) (eOut + b + 3)
      let aIn := a + 3 * rExp + 4
      let bInP := bIn + 1
      let inn := recParams L aIn bInP
      let dIn := inn.1
      let eIn := inn.2
      let dL := max (dOut + rExp + 2) (dIn + 3 * rExp + a + 5)
      let eL := max eOut bIn + rExp + eIn + 2
      (dL, eL)

/-- Recursive scaling-base exponent `E_max(L, a, b, c, λ)`. -/
def eMax : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, a, b, c, lam => a + b + c + lam + 10
  | L + 1, a, b, c, lam =>
      let out := recParams L (a + 1) (b + 1)
      let dOut := out.1
      let eOut := out.2
      let rExp := dOut + a + 3
      let bIn := rExp + max (dOut + 3) (eOut + b + 3)
      let aIn := a + 3 * rExp + 4
      let bInP := bIn + 1
      let inn := recParams L aIn bInP
      let dIn := inn.1
      let dL := (recParams (L + 1) a b).1
      let cIn := a + 3 * rExp + dIn + c + 4
      let lamOut := lam + rExp + 1
      let eL := dL + bIn + 5 * rExp + 2 * a + dIn + c + lam + 20
      max eL (max (eMax L aIn bInP cIn lam) (eMax L (a + 1) (b + 1) c lamOut))

/-- Explicit depth exponent `E(d) := E_max(d, 0, 1, 0, 0)` (with `E(1) = 199`,
`E(2) = 25059`, `E(3) = 199641530`, `E(4) = 7150971798036785`). -/
def depthExp (d : ℕ) : ℕ := eMax d 0 1 0 0

end CellProbeMembership.Internal
