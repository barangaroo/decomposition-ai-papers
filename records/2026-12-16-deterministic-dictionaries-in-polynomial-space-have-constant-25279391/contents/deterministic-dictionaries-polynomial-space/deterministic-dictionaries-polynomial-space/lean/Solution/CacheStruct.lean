import Solution.CleanState

/-!
# Cache-Determined `(L, B, ρ)`-Structures, `Λ`-Validity, and Online Deterministic Players

Shared definitions (`Type 0`, indexed by `Fin numCache` with `0 < numCache ≤ 2 ^ B` to avoid
universe polymorphism and `Fintype` transport) used by `FirstProbe`, `DepthCollapse`, and
`InductiveBound`.
-/

namespace CellProbeMembership.Internal

/-- Total root-address extractor returning `⟨0, hS⟩` on `.halt`. -/
def ROTree.rootAddrOrZero {w S : ℕ} (hS : 0 < S) : ROTree w S → Fin S
  | .halt _ => ⟨0, hS⟩
  | .read a _ => a

lemma ROTree.rootAddrOrZero_eq_rootAddr {w S : ℕ} (hS : 0 < S)
    (t : ROTree w S) (ht : t.isRootReading) :
    t.rootAddrOrZero hS = t.rootAddr ht := by
  cases t with
  | halt y => cases ht
  | read a next => rfl

lemma ROTree.bypass_depth_le_sub_one_of_rootAddrOrZero {w S L : ℕ} (hS : 0 < S)
    (val : Fin S → Option (Fin (2 ^ w))) (t : ROTree w S)
    (ht : t.isRootReading) (hval : (val (t.rootAddrOrZero hS)).isSome)
    (hd : t.depth ≤ L) :
    (t.bypass val).depth ≤ L - 1 := by
  rw [ROTree.rootAddrOrZero_eq_rootAddr hS t ht] at hval
  exact ROTree.bypass_depth_le_sub_one_of_isRootReading val t ht hval hd

/-- A cache-determined `(L, B, ρ)`-structure on `U ⊆ U_w`, with cache states indexed by
`Fin numCache` (`0 < numCache ≤ 2 ^ B`). -/
structure CacheStruct (w S L B : ℕ) (ρ : ℝ) (U : Finset (Fin (2 ^ w))) where
  numCache : ℕ
  hNumPos : 0 < numCache
  hNumLe : numCache ≤ 2 ^ B
  active : Fin numCache → Finset (Fin (2 ^ w))
  hActiveSub : ∀ v, active v ⊆ U
  hActiveCard : ∀ v, ρ * (U.card : ℝ) ≤ ((active v).card : ℝ)
  rtree : Fin numCache → Fin (2 ^ w) → ROTree w S
  hDepth : ∀ v x, x ∈ active v → (rtree v x).depth ≤ L

namespace CacheStruct

variable {w S L B : ℕ} {ρ : ℝ} {U : Finset (Fin (2 ^ w))}

/-- Every active key's read-only tree begins with a `.read` node. -/
def IsRootReading (st : CacheStruct w S L B ρ U) : Prop :=
  ∀ v x, x ∈ st.active v → (st.rtree v x).isRootReading

/-- Total first-probe address `a₁(x, v)` (equal to the root read address whenever
`st.IsRootReading` and `x ∈ st.active v`). -/
def a1 (st : CacheStruct w S L B ρ U) (hS : 0 < S)
    (v : Fin st.numCache) (x : Fin (2 ^ w)) : Fin S :=
  (st.rtree v x).rootAddrOrZero hS

/-- Pad any depth-0 leaves of `st` with a dummy read of cell `0`, preserving evaluations
and depth bound `L ≥ 1`. -/
def padRoot (st : CacheStruct w S L B ρ U) (hS : 0 < S) (hL : 1 ≤ L) :
    CacheStruct w S L B ρ U where
  numCache := st.numCache
  hNumPos := st.hNumPos
  hNumLe := st.hNumLe
  active := st.active
  hActiveSub := st.hActiveSub
  hActiveCard := st.hActiveCard
  rtree v x := (st.rtree v x).padRoot hS
  hDepth v x hx := ROTree.padRoot_depth_le hS (st.rtree v x) hL (st.hDepth v x hx)

lemma padRoot_isRootReading (st : CacheStruct w S L B ρ U) (hS : 0 < S) (hL : 1 ≤ L) :
    (st.padRoot hS hL).IsRootReading :=
  fun v x _ => ROTree.padRoot_isRootReading hS (st.rtree v x)

lemma padRoot_eval (st : CacheStruct w S L B ρ U) (hS : 0 < S) (hL : 1 ≤ L)
    (v : Fin st.numCache) (x : Fin (2 ^ w)) (M : Mem w S) :
    ((st.padRoot hS hL).rtree v x).eval M = (st.rtree v x).eval M :=
  ROTree.padRoot_eval hS M (st.rtree v x)

/-- Set of keys in `F(v₁) ∩ F(v₂)` whose first probe agrees under `v₁` and `v₂`. -/
def probeAgree (st : CacheStruct w S L B ρ U) (hS : 0 < S)
    (v₁ v₂ : Fin st.numCache) : Finset (Fin (2 ^ w)) :=
  (st.active v₁ ∩ st.active v₂).filter (fun x => st.a1 hS v₁ x = st.a1 hS v₂ x)

lemma probeAgree_comm (st : CacheStruct w S L B ρ U) (hS : 0 < S)
    (v₁ v₂ : Fin st.numCache) :
    st.probeAgree hS v₁ v₂ = st.probeAgree hS v₂ v₁ := by
  ext x
  simp [probeAgree, and_comm, eq_comm]

lemma probeAgree_self (st : CacheStruct w S L B ρ U) (hS : 0 < S)
    (v : Fin st.numCache) :
    st.probeAgree hS v v = st.active v := by
  ext x
  simp [probeAgree]

/-- Pair `(M, v)` is `Λ`-valid for `X` with respect to `st`:
1. `(st.rtree v x).eval M = true` for all `x ∈ X ∩ F(v)`; and
2. `|{x ∈ F(v) : (st.rtree v x).eval M = true}| ≤ Λ * N`. -/
def IsValidState (N : ℕ) (Λ : ℝ) (st : CacheStruct w S L B ρ U)
    (X : Finset (Fin (2 ^ w))) (M : Mem w S) (v : Fin st.numCache) : Prop :=
  (∀ x ∈ X ∩ st.active v, (st.rtree v x).eval M = true) ∧
  (((st.active v).filter (fun x => (st.rtree v x).eval M = true)).card : ℝ) ≤ Λ * (N : ℝ)

lemma padRoot_isValidState_iff (st : CacheStruct w S L B ρ U) (hS : 0 < S) (hL : 1 ≤ L)
    (N : ℕ) (Λ : ℝ) (X : Finset (Fin (2 ^ w))) (M : Mem w S) (v : Fin st.numCache) :
    (st.padRoot hS hL).IsValidState N Λ X M v ↔ st.IsValidState N Λ X M v := by
  simp [IsValidState, padRoot, ROTree.padRoot_eval]

lemma isValidState_of_subset (N : ℕ) (Λ : ℝ) (st : CacheStruct w S L B ρ U)
    {X X' : Finset (Fin (2 ^ w))} (hsub : X ⊆ X') (M : Mem w S) (v : Fin st.numCache)
    (hv : st.IsValidState N Λ X' M v) :
    st.IsValidState N Λ X M v := by
  refine ⟨fun x hx => hv.1 x ?_, hv.2⟩
  exact Finset.mem_inter.mpr ⟨hsub (Finset.mem_inter.mp hx).1, (Finset.mem_inter.mp hx).2⟩

end CacheStruct

/-- An online deterministic player for `(st, X_init, N')` starting from `(M_init, v_init)`.
Step costs are natural numbers `ℕ` satisfying `d_H(M_{t-1}, M_t) ≤ c_t` on every
`(U, X_init, N')`-valid delete-free batch sequence. -/
structure OnlinePlayer {w S L B : ℕ} {ρ : ℝ} {U : Finset (Fin (2 ^ w))}
    (st : CacheStruct w S L B ρ U) (X_init : Finset (Fin (2 ^ w))) (N' : ℕ)
    (M_init : Mem w S) (v_init : Fin st.numCache) where
  step : List (Batch w) → Mem w S × Fin st.numCache × ℕ
  hStepDist : ∀ H : List (Batch w), IsValidBatchSeq U X_init N' H →
    ∀ i : ℕ, 1 ≤ i → i ≤ H.length →
      hammingDist (if i = 1 then M_init else (step (H.take (i - 1))).1)
        (step (H.take i)).1 ≤ (step (H.take i)).2.2

namespace OnlinePlayer

variable {w S L B N' : ℕ} {ρ : ℝ} {U X_init : Finset (Fin (2 ^ w))}
  {st : CacheStruct w S L B ρ U} {M_init : Mem w S} {v_init : Fin st.numCache}

/-- Memory state after (possibly empty) history `H`. -/
def memOf (P : OnlinePlayer st X_init N' M_init v_init) (H : List (Batch w)) : Mem w S :=
  if H = [] then M_init else (P.step H).1

/-- Cache state after (possibly empty) history `H`. -/
def cacheOf (P : OnlinePlayer st X_init N' M_init v_init)
    (H : List (Batch w)) : Fin st.numCache :=
  if H = [] then v_init else (P.step H).2.1

/-- Total cost accumulated across all batches of (possibly empty) history `H`. -/
def totalCost (P : OnlinePlayer st X_init N' M_init v_init) (H : List (Batch w)) : ℕ :=
  ∑ i ∈ Finset.range H.length, (P.step (H.take (i + 1))).2.2

@[simp]
lemma totalCost_nil (P : OnlinePlayer st X_init N' M_init v_init) :
    P.totalCost [] = 0 := rfl

lemma totalCost_take_le (P : OnlinePlayer st X_init N' M_init v_init)
    (H : List (Batch w)) {k : ℕ} (hk : k ≤ H.length) :
    P.totalCost (H.take k) ≤ P.totalCost H := by
  unfold totalCost
  rw [List.length_take_of_le hk]
  have hsub : Finset.range k ⊆ Finset.range H.length := Finset.range_mono hk
  refine (Finset.sum_le_sum_of_subset hsub).trans_eq' ?_
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i + 1 ≤ k := Finset.mem_range.mp hi
  rw [List.take_take, Nat.min_eq_left hi']

lemma totalCost_snoc (P : OnlinePlayer st X_init N' M_init v_init)
    (H : List (Batch w)) (b : Batch w) :
    P.totalCost (H ++ [b]) = P.totalCost H + (P.step (H ++ [b])).2.2 := by
  unfold totalCost
  rw [List.length_append, List.length_singleton, Finset.sum_range_succ]
  congr 1
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i + 1 ≤ H.length := Finset.mem_range.mp hi
    rw [List.take_append_of_le_length hi']
  · have hlen : (H ++ [b]).length = H.length + 1 := by simp
    rw [← hlen, List.take_length]

lemma hammingDist_memOf_le_cost_diff (P : OnlinePlayer st X_init N' M_init v_init)
    {H : List (Batch w)} (hH : IsValidBatchSeqFrom U X_init H) (htot : totalOps H ≤ N')
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (hk₂ : k₂ ≤ H.length) :
    hammingDist (P.memOf (H.take k₁)) (P.memOf (H.take k₂)) ≤
      P.totalCost (H.take k₂) - P.totalCost (H.take k₁) := by
  induction k₂, hk using Nat.le_induction with
  | base => simp [hammingDist_self]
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
              intro h
              have := congrArg List.length h
              rw [List.length_take_of_le hk_le] at this
              simp at this
            simp [memOf, hne']
      have hnext : P.memOf (H.take (k + 1)) = (P.step (H.take (k + 1))).1 := by
        have hne' : H.take (k + 1) ≠ [] := by
          intro h
          have := congrArg List.length h
          rw [List.length_take_of_le hk₂] at this
          simp at this
        simp [memOf, hne']
      have hstep' : hammingDist (P.memOf (H.take k)) (P.memOf (H.take (k + 1))) ≤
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
      have htri := hammingDist_triangle (P.memOf (H.take k₁))
        (P.memOf (H.take k)) (P.memOf (H.take (k + 1)))
      have ih' := ih hk_le
      omega

end OnlinePlayer

end CellProbeMembership.Internal
