import Solution.DeltaReplayTheorems

/-!
# Randomness and Clairvoyant-Advice Complexity (Theorem 5)

Formalizes Section 6 (Theorem 5) of `PROOF.md` on top of the space-independent, AMQ-aware
Delta-Replay engine (`Solution.InductiveBound`, `Solution.DeltaReplayTheorems`):

1. **Multi-seed block concatenation (`concatMem`, `shiftROTree`, `mkEnsembleCacheStruct`):**
   combines `K` deterministic structures of `S = C * N` cells into a single depth-`d` scheme
   over `(K * C) * N` cells with `⌈log₂ K⌉` bits of advice.
2. **Theorem 5(a) (`thm5a_ensemble_cell_changes`):** general `K`-ensemble / clairvoyant-advice
   worst-case `≤ d`-probe cell-change lower bound (arbitrary `C`, arbitrary `M_init` per member,
   `δ`-AMQ).
3. **Theorem 5(b) (`thm5b_random_bits_worst_case_lookup`):** `Ω(log N)` random-bit and
   failure-probability `γ ∈ [0, 1)` lower bound in linear and polynomial space `S ≤ N^c`
   (exact and `δ`-AMQ), including clairvoyant advice and general `γ ∈ (0, 1)` consequences.
4. **Theorem 5(c) (`thm5c_sublog_randomness_lookup_tradeoff`):** growing-`d` / sublogarithmic
   randomness lookup depth trade-off `d > (1/2) log₂ log₂ Q_rand - 3` in linear space `S ≤ C * N`.
5. **Theorem 5(d) (`thm5d_ensemble_amortized_exact`, `thm5d_ensemble_amortized_amq`,
   `thm5d_random_bits_amortized_linear_space`):** multi-copy Clean-and-Kill amortized lookup
   and update lower bounds without any worst-case `d` assumption.
-/

namespace CellProbeMembership.Internal

open scoped Classical

/-! ## 1. Block Concatenation & Ensemble Scheme -/

/-- Canonical bijection `Fin K × Fin (C * N) ≃ Fin ((K * C) * N)`. -/
def blockEquiv (K C N : ℕ) : Fin K × Fin (C * N) ≃ Fin ((K * C) * N) :=
  finProdFinEquiv.trans (finCongr (Nat.mul_assoc K C N).symm)

/-- Concatenate `K` memories of `C * N` cells into one memory of `(K * C) * N` cells. -/
def concatMem {w K C N : ℕ} (mems : Fin K → Mem w (C * N)) : Mem w ((K * C) * N) :=
  fun a => let p := (blockEquiv K C N).symm a; mems p.1 p.2

/-- Shift a read-only decision tree over `C * N` cells into block `i` of `(K * C) * N` cells. -/
def shiftROTree {w K C N : ℕ} (i : Fin K) : ROTree w (C * N) → ROTree w ((K * C) * N)
  | .halt b => .halt b
  | .read a next => .read (blockEquiv K C N (i, a)) (fun v => shiftROTree i (next v))

lemma shiftROTree_depth {w K C N : ℕ} (i : Fin K) (t : ROTree w (C * N)) :
    (shiftROTree i t).depth = t.depth := by
  induction t with
  | halt _ => rfl
  | read a next ih =>
      simp only [shiftROTree, ROTree.depth]
      congr 1
      apply Finset.sup_congr rfl
      intro v _
      exact ih v

lemma shiftROTree_eval_concatMem {w K C N : ℕ} (i : Fin K) (t : ROTree w (C * N))
    (mems : Fin K → Mem w (C * N)) :
    (shiftROTree i t).eval (concatMem mems) = t.eval (mems i) := by
  induction t with
  | halt _ => rfl
  | read a next ih =>
      simp only [shiftROTree, ROTree.eval, concatMem, Equiv.symm_apply_apply]
      exact ih (mems i a)

lemma hammingDist_concatMem {w K C N : ℕ} (mems₁ mems₂ : Fin K → Mem w (C * N)) :
    hammingDist (concatMem mems₁) (concatMem mems₂) =
      ∑ i : Fin K, hammingDist (mems₁ i) (mems₂ i) := by
  unfold hammingDist
  have h1 :
      (Finset.univ.filter fun a : Fin ((K * C) * N) =>
          concatMem mems₁ a ≠ concatMem mems₂ a).card =
        (Finset.univ.filter fun p : Fin K × Fin (C * N) =>
          mems₁ p.1 p.2 ≠ mems₂ p.1 p.2).card := by
    refine Finset.card_bij (fun a _ => (blockEquiv K C N).symm a) ?_ ?_ ?_
    · intro a ha
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2⟩
    · intro a₁ _ a₂ _ h
      exact (blockEquiv K C N).symm.injective h
    · intro p hp
      refine ⟨blockEquiv K C N p, ?_, (blockEquiv K C N).symm_apply_apply p⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      change mems₁ ((blockEquiv K C N).symm (blockEquiv K C N p)).1
          ((blockEquiv K C N).symm (blockEquiv K C N p)).2 ≠
        mems₂ ((blockEquiv K C N).symm (blockEquiv K C N p)).1
          ((blockEquiv K C N).symm (blockEquiv K C N p)).2
      rw [(blockEquiv K C N).symm_apply_apply p]
      exact (Finset.mem_filter.mp hp).2
  rw [h1]
  have h2 :
      (Finset.univ.filter fun p : Fin K × Fin (C * N) =>
          mems₁ p.1 p.2 ≠ mems₂ p.1 p.2) =
        Finset.univ.biUnion fun i : Fin K =>
          (Finset.univ.filter fun j : Fin (C * N) => mems₁ i j ≠ mems₂ i j).map
            ⟨fun j => (i, j), fun _ _ h => (Prod.ext_iff.mp h).2⟩ := by
    ext ⟨i, j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_map]
    constructor
    · intro h; exact ⟨i, j, h, rfl⟩
    · rintro ⟨a, b, h, hab⟩; cases hab; exact h
  rw [h2, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.card_map]
  · intro i₁ _ i₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
    obtain ⟨_, _, rfl⟩ := hp₁
    obtain ⟨_, _, hEq⟩ := hp₂
    exact hne (Prod.mk.inj hEq).1.symm

/-- Depth-`d` ensemble cache structure on `U = Finset.univ` combining `K` deterministic structures
with `B = ⌈log₂ K⌉` bits of advice and density `ρ = 1`. -/
noncomputable def mkEnsembleCacheStruct {w K C N : ℕ} (hK : 1 ≤ K) (d : ℕ)
    (D : Fin K → MembershipStructure w (C * N)) :
    CacheStruct w ((K * C) * N) d (Nat.clog 2 K) 1 Finset.univ where
  numCache := K
  hNumPos := by omega
  hNumLe := Nat.le_pow_clog (by norm_num) K
  active _ := Finset.univ
  hActiveSub _ := Finset.Subset.refl _
  hActiveCard _ := by simp
  rtree i x := shiftROTree i (extractROTree d ((D i).tree (.lookup x)))
  hDepth i x _ := by
    rw [shiftROTree_depth]
    exact extractROTree_depth_le d ((D i).tree (.lookup x))

private lemma clog_two_le_self (K : ℕ) : Nat.clog 2 K ≤ K :=
  (Nat.clog_le_iff_le_pow (by norm_num)).mpr (Nat.lt_two_pow_self.le)

private lemma dParam_add_eight_le_depthExp (d : ℕ) : dParam d 0 1 + 8 ≤ depthExp d := by
  change dParam d 0 1 + 8 ≤ eMax d 0 1 0 0
  cases d with
  | zero => rw [dParam_zero, eMax_zero]
  | succ L =>
      have h := eStep_le_eMax L 0 1 0 0
      unfold eStep at h
      omega

/-! ## 2. Frozen Execution & Theorem 5(a) -/

/-- A deterministic structure `(D, M_init)` is `(d, δ, B_cc)`-good on pure distinct insertions
`ks` if every prefix `ks.take t` (`0 ≤ t ≤ ks.length`) yields a `δ`-valid memory on which every
lookup makes at most `d` probes, and total cell-content changes along `ks` are at most `B_cc`. -/
def IsGoodOnInserts {w S : ℕ} (D : MembershipStructure w S) (M_init : Mem w S)
    (d : ℕ) (δ : ℝ) (B_cc : ℕ) (ks : List (Fin (2 ^ w))) : Prop :=
  (∀ t : ℕ, t ≤ ks.length →
    let M_t := (execSeqFrom D M_init ∅ ((ks.take t).map Op.insert)).1
    IsDeltaValid D δ M_t (ks.take t).toFinset ∧
    ∀ x : Fin (2 ^ w), (execTree M_t (D.tree (.lookup x))).2.2 ≤ d) ∧
  cellChangesFrom D M_init (ks.map Op.insert) ≤ B_cc

private def padMem_embed {w S S' : ℕ} (_hS : S ≤ S') (M : Mem w S) : Mem w S' :=
  fun a' => if h : a'.1 < S then M ⟨a'.1, h⟩ else 0

private lemma restrictMem_padMem_embed {w S S' : ℕ} (hS : S ≤ S') (M : Mem w S) :
    restrictMem hS (padMem_embed hS M) = M := by
  funext a
  simp [restrictMem, padMem_embed, a.2]

private lemma isGoodOnInserts_embed {w S S' : ℕ} (hS : S ≤ S')
    (D : MembershipStructure w S) (M_init : Mem w S)
    (d : ℕ) (δ : ℝ) (B_cc : ℕ) (ks : List (Fin (2 ^ w))) :
    IsGoodOnInserts (embedStructure hS D) (padMem_embed hS M_init) d δ B_cc ks ↔
      IsGoodOnInserts D M_init d δ B_cc ks := by
  unfold IsGoodOnInserts
  have hmem : ∀ s : List (Op w),
      restrictMem hS (execSeqFrom (embedStructure hS D) (padMem_embed hS M_init) ∅ s).1 =
        (execSeqFrom D M_init ∅ s).1 := by
    intro s
    have h := (execSeqFrom_embedStructure hS D (padMem_embed hS M_init) ∅ s).1
    rw [restrictMem_padMem_embed] at h
    exact h
  have hcc : cellChangesFrom (embedStructure hS D) (padMem_embed hS M_init) (ks.map Op.insert) =
      cellChangesFrom D M_init (ks.map Op.insert) := by
    rw [cellChangesFrom_embedStructure, restrictMem_padMem_embed]
  rw [hcc]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun t ht => ?_, h2⟩
    obtain ⟨hdv, hpr⟩ := h1 t ht
    rw [isDeltaValid_embedStructure, hmem] at hdv
    refine ⟨hdv, fun x => ?_⟩
    have hx := hpr x
    have hp := congrArg Prod.snd (execTree_embedTree hS
      (execSeqFrom (embedStructure hS D) (padMem_embed hS M_init) ∅ ((ks.take t).map Op.insert)).1
      (D.tree (.lookup x))).2
    rw [hmem] at hp
    change (execTree _ (embedTree hS (D.tree (.lookup x)))).2.2 ≤ d at hx
    rwa [hp] at hx
  · rintro ⟨h1, h2⟩
    refine ⟨fun t ht => ?_, h2⟩
    obtain ⟨hdv, hpr⟩ := h1 t ht
    refine ⟨?_, fun x => ?_⟩
    · rw [isDeltaValid_embedStructure, hmem]; exact hdv
    · have hp := congrArg Prod.snd (execTree_embedTree hS
        (execSeqFrom (embedStructure hS D) (padMem_embed hS M_init) ∅ ((ks.take t).map Op.insert)).1
        (D.tree (.lookup x))).2
      rw [hmem] at hp
      change (execTree _ (embedTree hS (D.tree (.lookup x)))).2.2 ≤ d
      rw [hp]
      exact hpr x

/-- State of one member during frozen execution along pure insertions. -/
private structure FrzState (w S : ℕ) where
  mem : Mem w S
  setState : Finset (Fin (2 ^ w))
  cost : ℕ
  alive : Bool

private noncomputable def frzInit {w S : ℕ} (D : MembershipStructure w S) (M_init : Mem w S)
    (d : ℕ) (δ : ℝ) : FrzState w S :=
  let ok : Bool :=
    decide (IsDeltaValid D δ M_init ∅ ∧
      ∀ x : Fin (2 ^ w), (execTree M_init (D.tree (.lookup x))).2.2 ≤ d)
  ⟨M_init, ∅, 0, ok⟩

private noncomputable def frzStepOne {w S : ℕ} (D : MembershipStructure w S)
    (d : ℕ) (δ : ℝ) (B_cc : ℕ) (st : FrzState w S) (k : Fin (2 ^ w)) : FrzState w S :=
  let X' := insert k st.setState
  if st.alive then
    let M' := (execTree st.mem (D.tree (.insert k))).1
    let dc := hammingDist st.mem M'
    if st.cost + dc ≤ B_cc ∧ IsDeltaValid D δ M' X' ∧
        ∀ x : Fin (2 ^ w), (execTree M' (D.tree (.lookup x))).2.2 ≤ d then
      ⟨M', X', st.cost + dc, true⟩
    else
      ⟨st.mem, X', st.cost, false⟩
  else
    ⟨st.mem, X', st.cost, false⟩

private noncomputable def frzRun {w S : ℕ} (D : MembershipStructure w S)
    (d : ℕ) (δ : ℝ) (B_cc : ℕ) (st : FrzState w S) : List (Fin (2 ^ w)) → FrzState w S
  | [] => st
  | k :: rest => frzRun D d δ B_cc (frzStepOne D d δ B_cc st k) rest

private lemma frzRun_append {w S : ℕ} (D : MembershipStructure w S)
    (d : ℕ) (δ : ℝ) (B_cc : ℕ) (st : FrzState w S) (ks₁ ks₂ : List (Fin (2 ^ w))) :
    frzRun D d δ B_cc st (ks₁ ++ ks₂) =
      frzRun D d δ B_cc (frzRun D d δ B_cc st ks₁) ks₂ := by
  induction ks₁ generalizing st with
  | nil => rfl
  | cons k rest ih => exact ih _

private lemma frzStepOne_props {w S : ℕ} (D : MembershipStructure w S)
    (d : ℕ) (δ : ℝ) (B_cc : ℕ) (st : FrzState w S) (k : Fin (2 ^ w))
    (hc : st.cost ≤ B_cc) :
    let st' := frzStepOne D d δ B_cc st k
    st'.cost ≤ B_cc ∧ st.cost ≤ st'.cost ∧
      hammingDist st.mem st'.mem ≤ st'.cost - st.cost ∧
      st'.setState = insert k st.setState := by
  dsimp only [frzStepOne]
  split_ifs with h1 h2
  · refine ⟨h2.1, Nat.le_add_right _ _, by rw [Nat.add_sub_cancel_left], rfl⟩
  · refine ⟨hc, le_rfl, by simp [hammingDist_self], rfl⟩
  · refine ⟨hc, le_rfl, by simp [hammingDist_self], rfl⟩

private lemma frzRun_props {w S : ℕ} (D : MembershipStructure w S)
    (d : ℕ) (δ : ℝ) (B_cc : ℕ) (st : FrzState w S) (ks : List (Fin (2 ^ w)))
    (hc : st.cost ≤ B_cc) :
    let st' := frzRun D d δ B_cc st ks
    st'.cost ≤ B_cc ∧ st.cost ≤ st'.cost ∧
      hammingDist st.mem st'.mem ≤ st'.cost - st.cost ∧
      st'.setState = st.setState ∪ ks.toFinset := by
  induction ks generalizing st with
  | nil =>
      refine ⟨hc, le_rfl, by simp [frzRun, hammingDist_self], by simp [frzRun]⟩
  | cons k rest ih =>
      obtain ⟨hc1, hle1, hd1, hX1⟩ := frzStepOne_props D d δ B_cc st k hc
      obtain ⟨hc2, hle2, hd2, hX2⟩ := ih (frzStepOne D d δ B_cc st k) hc1
      refine ⟨hc2, le_trans hle1 hle2, ?_, ?_⟩
      · have htri := hammingDist_triangle st.mem (frzStepOne D d δ B_cc st k).mem
          (frzRun D d δ B_cc (frzStepOne D d δ B_cc st k) rest).mem
        change hammingDist st.mem (frzRun D d δ B_cc (frzStepOne D d δ B_cc st k) rest).mem ≤
          (frzRun D d δ B_cc (frzStepOne D d δ B_cc st k) rest).cost - st.cost
        omega
      · simp only [frzRun, hX2, hX1, List.toFinset_cons]
        ext x; simp

private lemma cellChangesFrom_append {w S : ℕ} (D : MembershipStructure w S)
    (M : Mem w S) (s₁ s₂ : List (Op w)) :
    cellChangesFrom D M (s₁ ++ s₂) =
      cellChangesFrom D M s₁ + cellChangesFrom D (execSeqFrom D M ∅ s₁).1 s₂ := by
  induction s₁ generalizing M with
  | nil => simp [cellChangesFrom, execSeqFrom]
  | cons σ rest ih =>
      simp only [List.cons_append, cellChangesFrom, execSeqFrom]
      rw [execSeqFrom_mem_indep D _ (applyOp ∅ σ) ∅]
      rw [ih (execTree M (D.tree σ)).1]
      omega

private lemma frzRun_eq_of_good {w S : ℕ} (D : MembershipStructure w S) (M_init : Mem w S)
    (d : ℕ) (δ : ℝ) (B_cc : ℕ) (ks : List (Fin (2 ^ w)))
    (hgood : IsGoodOnInserts D M_init d δ B_cc ks) :
    let st := frzRun D d δ B_cc (frzInit D M_init d δ) ks
    st.alive = true ∧
      st.mem = (execSeqFrom D M_init ∅ (ks.map Op.insert)).1 ∧
      st.cost = cellChangesFrom D M_init (ks.map Op.insert) ∧
      st.setState = ks.toFinset := by
  suffices h : ∀ t : ℕ, t ≤ ks.length →
      let st := frzRun D d δ B_cc (frzInit D M_init d δ) (ks.take t)
      st.alive = true ∧
        st.mem = (execSeqFrom D M_init ∅ ((ks.take t).map Op.insert)).1 ∧
        st.cost = cellChangesFrom D M_init ((ks.take t).map Op.insert) ∧
        st.setState = (ks.take t).toFinset by
    simpa [List.take_length] using h ks.length le_rfl
  intro t ht
  induction t with
  | zero =>
      have h0 := hgood.1 0 (Nat.zero_le _)
      simp only [List.take_zero, List.map_nil, execSeqFrom, List.toFinset_nil] at h0
      refine ⟨?_, rfl, rfl, rfl⟩
      simp only [List.take_zero, frzRun, frzInit]
      exact decide_eq_true h0
  | succ t ih =>
      obtain ⟨ha, hm, hc, hX⟩ := ih (by omega)
      have htake : ks.take (t + 1) = ks.take t ++ [ks[t]'(by omega)] :=
        List.take_succ_eq_append_getElem (by omega)
      rw [htake, frzRun_append]
      dsimp only [frzRun, frzStepOne]
      rw [ha, hm, hc, hX]
      have hmap_snoc : ((ks.take t ++ [ks[t]'(by omega)]).map Op.insert) =
          (ks.take t).map Op.insert ++ [Op.insert (ks[t]'(by omega))] := List.map_append
      have hmem_snoc :
          (execSeqFrom D M_init ∅ ((ks.take t ++ [ks[t]'(by omega)]).map Op.insert)).1 =
            (execTree (execSeqFrom D M_init ∅ ((ks.take t).map Op.insert)).1
              (D.tree (.insert (ks[t]'(by omega))))).1 := by
        rw [hmap_snoc, execSeqFrom_append]
        simp [execSeqFrom]
      have hcc_snoc :
          cellChangesFrom D M_init ((ks.take t ++ [ks[t]'(by omega)]).map Op.insert) =
            cellChangesFrom D M_init ((ks.take t).map Op.insert) +
              hammingDist (execSeqFrom D M_init ∅ ((ks.take t).map Op.insert)).1
                (execTree (execSeqFrom D M_init ∅ ((ks.take t).map Op.insert)).1
                  (D.tree (.insert (ks[t]'(by omega))))).1 := by
        rw [hmap_snoc, cellChangesFrom_append]
        simp [cellChangesFrom]
      have hX_snoc : (ks.take t ++ [ks[t]'(by omega)]).toFinset =
          insert (ks[t]'(by omega)) (ks.take t).toFinset := by
        rw [List.toFinset_append, List.toFinset_cons, List.toFinset_nil, Finset.union_comm]
        simp
      have hcc_le : cellChangesFrom D M_init ((ks.take t ++ [ks[t]'(by omega)]).map Op.insert) ≤ B_cc := by
        have hsplit : ks = ks.take (t + 1) ++ ks.drop (t + 1) := (List.take_append_drop _ _).symm
        have htot := hgood.2
        rw [hsplit, List.map_append, cellChangesFrom_append, htake] at htot
        omega
      have hgood_t1 := hgood.1 (t + 1) ht
      rw [htake] at hgood_t1
      have hcond :
          cellChangesFrom D M_init ((ks.take t).map Op.insert) +
              hammingDist (execSeqFrom D M_init ∅ ((ks.take t).map Op.insert)).1
                (execTree (execSeqFrom D M_init ∅ ((ks.take t).map Op.insert)).1
                  (D.tree (.insert (ks[t]'(by omega))))).1 ≤ B_cc ∧
            IsDeltaValid D δ
              (execTree (execSeqFrom D M_init ∅ ((ks.take t).map Op.insert)).1
                (D.tree (.insert (ks[t]'(by omega))))).1
              (insert (ks[t]'(by omega)) (ks.take t).toFinset) ∧
            ∀ x : Fin (2 ^ w),
              (execTree
                (execTree (execSeqFrom D M_init ∅ ((ks.take t).map Op.insert)).1
                  (D.tree (.insert (ks[t]'(by omega))))).1
                (D.tree (.lookup x))).2.2 ≤ d := by
        refine ⟨by omega, ?_, ?_⟩
        · rw [← hmem_snoc, ← hX_snoc]; exact hgood_t1.1
        · intro x; rw [← hmem_snoc]; exact hgood_t1.2 x
      simp only [ite_true]
      have hite :
          (if cellChangesFrom D M_init ((ks.take t).map Op.insert) +
                hammingDist (execSeqFrom D M_init ∅ ((ks.take t).map Op.insert)).1
                  (execTree (execSeqFrom D M_init ∅ ((ks.take t).map Op.insert)).1
                    (D.tree (.insert (ks[t]'(by omega))))).1 ≤ B_cc ∧
              IsDeltaValid D δ
                (execTree (execSeqFrom D M_init ∅ ((ks.take t).map Op.insert)).1
                  (D.tree (.insert (ks[t]'(by omega))))).1
                (insert (ks[t]'(by omega)) (ks.take t).toFinset) ∧
              ∀ x : Fin (2 ^ w),
                (execTree
                  (execTree (execSeqFrom D M_init ∅ ((ks.take t).map Op.insert)).1
                    (D.tree (.insert (ks[t]'(by omega))))).1
                  (D.tree (.lookup x))).2.2 ≤ d then
            FrzState.mk
              (execTree (execSeqFrom D M_init ∅ ((ks.take t).map Op.insert)).1
                (D.tree (.insert (ks[t]'(by omega))))).1
              (insert (ks[t]'(by omega)) (ks.take t).toFinset)
              (cellChangesFrom D M_init ((ks.take t).map Op.insert) +
                hammingDist (execSeqFrom D M_init ∅ ((ks.take t).map Op.insert)).1
                  (execTree (execSeqFrom D M_init ∅ ((ks.take t).map Op.insert)).1
                    (D.tree (.insert (ks[t]'(by omega))))).1)
              true
          else
            FrzState.mk
              (execSeqFrom D M_init ∅ ((ks.take t).map Op.insert)).1
              (insert (ks[t]'(by omega)) (ks.take t).toFinset)
              (cellChangesFrom D M_init ((ks.take t).map Op.insert))
              false) =
          FrzState.mk
            (execTree (execSeqFrom D M_init ∅ ((ks.take t).map Op.insert)).1
              (D.tree (.insert (ks[t]'(by omega))))).1
            (insert (ks[t]'(by omega)) (ks.take t).toFinset)
            (cellChangesFrom D M_init ((ks.take t).map Op.insert) +
              hammingDist (execSeqFrom D M_init ∅ ((ks.take t).map Op.insert)).1
                (execTree (execSeqFrom D M_init ∅ ((ks.take t).map Op.insert)).1
                  (D.tree (.insert (ks[t]'(by omega))))).1)
            true := by
        split_ifs
        rfl
      rw [hite]
      exact ⟨rfl, hmem_snoc.symm, hcc_snoc.symm, hX_snoc.symm⟩

private lemma roTree_amq_valid_of_good {w S N d : ℕ} {δ : ℝ}
    {D : MembershipStructure w S} {M : Mem w S} {X : Finset (Fin (2 ^ w))}
    (hN : 1 ≤ N) (hX : X.card ≤ N) (hdv : IsDeltaValid D δ M X)
    (hclean : ∀ x : Fin (2 ^ w), (execTree M (D.tree (.lookup x))).2.2 ≤ d) :
    (∀ x ∈ X, (extractROTree d (D.tree (.lookup x))).eval M = true) ∧
    (((Finset.univ.filter fun x : Fin (2 ^ w) =>
        (extractROTree d (D.tree (.lookup x))).eval M = true).card : ℝ) ≤
      (1 + δ * (2 : ℝ) ^ w / (N : ℝ)) * (N : ℝ)) := by
  have heq : ∀ x : Fin (2 ^ w),
      (extractROTree d (D.tree (.lookup x))).eval M = (execTree M (D.tree (.lookup x))).2.1 :=
    fun x => extractROTree_eval_of_probes_le d M (D.tree (.lookup x)) (hclean x)
  refine ⟨fun x hx => by rw [heq x]; exact hdv.1 x hx, ?_⟩
  have hsub :
      (Finset.univ.filter fun x : Fin (2 ^ w) =>
          (extractROTree d (D.tree (.lookup x))).eval M = true) ⊆
        X ∪ (Finset.univ.filter fun x : Fin (2 ^ w) =>
          x ∉ X ∧ (execTree M (D.tree (.lookup x))).2.1 = true) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, heq x] at hx
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hxX : x ∈ X
    · exact Or.inl hxX
    · exact Or.inr ⟨hxX, hx⟩
  have hcard :
      ((Finset.univ.filter fun x : Fin (2 ^ w) =>
          (extractROTree d (D.tree (.lookup x))).eval M = true).card : ℝ) ≤
        (X.card : ℝ) +
          ((Finset.univ.filter fun x : Fin (2 ^ w) =>
            x ∉ X ∧ (execTree M (D.tree (.lookup x))).2.1 = true).card : ℝ) := by
    have hnat := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    exact_mod_cast hnat
  have hX_r : (X.card : ℝ) ≤ (N : ℝ) := by exact_mod_cast hX
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hmul : (1 + δ * (2 : ℝ) ^ w / (N : ℝ)) * (N : ℝ) = (N : ℝ) + δ * (2 : ℝ) ^ w := by
    field_simp [hNpos.ne']
  linarith [hdv.2]

private lemma flatten_valid_batch_seq {w : ℕ}
    (U X : Finset (Fin (2 ^ w))) (H : List (Batch w))
    (hH : IsValidBatchSeqFrom U X H) :
    H.flatten.Nodup ∧ (∀ x ∈ H.flatten, x ∉ X) ∧
      X ∪ H.flatten.toFinset = seqSetState X H := by
  induction H generalizing X with
  | nil => simp [seqSetState]
  | cons b rest ih =>
      obtain ⟨hnd_r, hfr_r, hset_r⟩ := ih (applyBatch X b) hH.2
      refine ⟨?_, ?_, ?_⟩
      · simp only [List.flatten_cons, List.nodup_append]
        refine ⟨hH.1.2.1, hnd_r, fun x hxb y hyr hxy => ?_⟩
        subst hxy
        exact hfr_r x hyr (Finset.mem_union_right X (List.mem_toFinset.mpr hxb))
      · intro x hx
        simp only [List.flatten_cons, List.mem_append] at hx
        rcases hx with hxb | hxr
        · exact (hH.1.2.2 x hxb).2
        · intro hxX
          exact hfr_r x hxr (Finset.mem_union_left _ hxX)
      · simp only [List.flatten_cons, List.toFinset_append, seqSetState_cons]
        rw [← Finset.union_assoc]
        exact hset_r

private lemma flatten_len_eq_totalOps {w : ℕ} (H : List (Batch w)) :
    H.flatten.length = totalOps H := by
  induction H with
  | nil => rfl
  | cons b rest ih => simp [totalOps, ih]

private lemma isValidBatchSeqFrom_take' {w : ℕ} (U X : Finset (Fin (2 ^ w)))
    (H : List (Batch w)) (hH : IsValidBatchSeqFrom U X H) (j : ℕ) :
    IsValidBatchSeqFrom U X (H.take j) := by
  induction j generalizing X H with
  | zero => simp [IsValidBatchSeqFrom]
  | succ j ih =>
      cases H with
      | nil => simp [IsValidBatchSeqFrom]
      | cons b rest => exact ⟨hH.1, ih (applyBatch X b) rest hH.2⟩

/-- **Theorem 5(a) (General `K`-Ensemble / Clairvoyant-Advice Cell-Change Lower Bound):**
For any `K`-ensemble `{(D i, M_init i)}_{i : Fin K}` of space `S = C * N` cells (no `C ≤ β`),
under `β ^ depthExp d ≤ N` and `N * (K * C)^d * Λ * β ^ depthExp d ≤ 2^w`, there exists a
single pure distinct insertion sequence `ks` (`ks.Nodup`, `ks.length ≤ N`) on which **no**
member `i : Fin K` is `(d, δ, ⌊β / (10^6 * 21^d * K)⌋ * N)`-good. -/
theorem thm5a_ensemble_cell_changes
    (N w C K d β : ℕ) (δ : ℝ)
    (hN : 16 ≤ N)
    (hw : Nat.ceil (Real.logb 2 (N : ℝ)) + 2 ≤ w)
    (hC : 1 ≤ C)
    (hK : 1 ≤ K)
    (_hd : 1 ≤ d)
    (hδ : 0 ≤ δ)
    (hβ1 : 1000000 ≤ β)
    (hβw : w ≤ β)
    (hβK : 1000000 * 21 ^ d * K ≤ β)
    (hβN : β ^ depthExp d ≤ N)
    (hβU : (N : ℝ) * ((K * C : ℕ) : ℝ) ^ d * (1 + δ * (2 : ℝ) ^ w / (N : ℝ)) *
      (β : ℝ) ^ depthExp d ≤ (2 : ℝ) ^ w)
    (D : Fin K → MembershipStructure w (C * N))
    (M_init : Fin K → Mem w (C * N)) :
    ∃ ks : List (Fin (2 ^ w)),
      ks.Nodup ∧ ks.length ≤ N ∧
      ∀ i : Fin K,
        ¬ IsGoodOnInserts (D i) (M_init i) d δ ((β / (1000000 * 21 ^ d * K)) * N) ks := by
  by_contra hAll
  push Not at hAll
  let T_seed : ℕ := β / (1000000 * 21 ^ d * K)
  have hTseed_pos : 1 ≤ T_seed := Nat.div_pos hβK (by positivity)
  let T' : ℕ := K * T_seed
  have hT' : 1 ≤ T' := Nat.mul_pos (by omega) (by omega)
  have hβT : 1000000 * 21 ^ d * T' ≤ β := by
    have hmul := Nat.mul_div_le β (1000000 * 21 ^ d * K)
    calc 1000000 * 21 ^ d * T' = 1000000 * 21 ^ d * K * T_seed := by dsimp [T']; ring
      _ ≤ β := hmul
  let B_cc : ℕ := T_seed * N
  let Λ₀ : ℝ := 1 + δ * (2 : ℝ) ^ w / (N : ℝ)
  have hΛ₀ : (1 : ℝ) ≤ Λ₀ := by
    have : (0 : ℝ) ≤ δ * (2 : ℝ) ^ w / (N : ℝ) := by positivity
    linarith
  let st := mkEnsembleCacheStruct hK d D
  -- Witness choice function for any pure distinct sequence `ks` of length `≤ N`
  have hInitEx : ∃ i : Fin K, IsGoodOnInserts (D i) (M_init i) d δ B_cc [] :=
    hAll [] List.nodup_nil (Nat.zero_le N)
  let i₀ : Fin K := Classical.choose hInitEx
  have hi₀ : IsGoodOnInserts (D i₀) (M_init i₀) d δ B_cc [] := Classical.choose_spec hInitEx
  let M_cat_init : Mem w ((K * C) * N) := concatMem M_init
  let runI (i : Fin K) (H : List (Batch w)) : FrzState w (C * N) :=
    frzRun (D i) d δ B_cc (frzInit (D i) (M_init i) d δ) H.flatten
  let totCost (H : List (Batch w)) : ℕ := ∑ i : Fin K, (runI i H).cost
  let pickCache (H : List (Batch w)) : Fin K :=
    if h : H.flatten.Nodup ∧ H.flatten.length ≤ N then
      Classical.choose (hAll H.flatten h.1 h.2)
    else i₀
  let P : OnlinePlayer st ∅ N M_cat_init i₀ := {
    step := fun H =>
      let prev := H.take (H.length - 1)
      (concatMem (fun i => (runI i H).mem), pickCache H, totCost H - totCost prev)
    hStepDist := by
      intro H hH j hj1 hjlen
      have hlen_j : (H.take j).length = j := List.length_take_of_le hjlen
      have hprev_eq : (H.take j).take ((H.take j).length - 1) = H.take (j - 1) := by
        rw [hlen_j, List.take_take, Nat.min_eq_left (by omega)]
      have hsplit : H.take j = H.take (j - 1) ++ [H[j - 1]'(by omega)] := by
        have := List.take_succ_eq_append_getElem (l := H) (i := j - 1) (by omega)
        rwa [Nat.sub_add_cancel hj1] at this
      have hrun_step : ∀ i : Fin K,
          runI i (H.take j) =
            frzRun (D i) d δ B_cc (runI i (H.take (j - 1))) (H[j - 1]'(by omega)) := by
        intro i
        dsimp only [runI]
        rw [hsplit, List.flatten_append, frzRun_append]
        simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
      have hcost_prev_le : ∀ i : Fin K, (runI i (H.take (j - 1))).cost ≤ B_cc := by
        intro i
        exact (frzRun_props (D i) d δ B_cc (frzInit (D i) (M_init i) d δ)
          (H.take (j - 1)).flatten (Nat.zero_le B_cc)).1
      have hper : ∀ i : Fin K,
          (runI i (H.take (j - 1))).cost ≤ (runI i (H.take j)).cost ∧
          hammingDist (runI i (H.take (j - 1))).mem (runI i (H.take j)).mem ≤
            (runI i (H.take j)).cost - (runI i (H.take (j - 1))).cost := by
        intro i
        rw [hrun_step i]
        have hp := frzRun_props (D i) d δ B_cc (runI i (H.take (j - 1)))
          (H[j - 1]'(by omega)) (hcost_prev_le i)
        exact ⟨hp.2.1, hp.2.2.1⟩
      have hmem_prev :
          (if j = 1 then M_cat_init else concatMem (fun i => (runI i (H.take (j - 1))).mem)) =
            concatMem (fun i => (runI i (H.take (j - 1))).mem) := by
        split_ifs with hj
        · subst hj; rfl
        · rfl
      change hammingDist
          (if j = 1 then M_cat_init else concatMem (fun i => (runI i (H.take (j - 1))).mem))
          (concatMem (fun i => (runI i (H.take j)).mem)) ≤
        totCost (H.take j) - totCost ((H.take j).take ((H.take j).length - 1))
      rw [hmem_prev, hprev_eq, hammingDist_concatMem]
      have hsum_le : ∑ i : Fin K, hammingDist (runI i (H.take (j - 1))).mem (runI i (H.take j)).mem ≤
          ∑ i : Fin K, ((runI i (H.take j)).cost - (runI i (H.take (j - 1))).cost) :=
        Finset.sum_le_sum fun i _ => (hper i).2
      have hsum_sub :
          ∑ i : Fin K, ((runI i (H.take j)).cost - (runI i (H.take (j - 1))).cost) =
            (∑ i : Fin K, (runI i (H.take j)).cost) -
              (∑ i : Fin K, (runI i (H.take (j - 1))).cost) := by
        have hadd :
            (∑ i : Fin K, ((runI i (H.take j)).cost - (runI i (H.take (j - 1))).cost)) +
              (∑ i : Fin K, (runI i (H.take (j - 1))).cost) =
            ∑ i : Fin K, (runI i (H.take j)).cost := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (hper i).1
        omega
      simpa [totCost, hsum_sub] using hsum_le
  }
  have hInitValid : st.IsValidState N Λ₀ ∅ M_cat_init i₀ := by
    have h0 := hi₀.1 0 (Nat.zero_le _)
    simp only [List.take_zero, List.map_nil, execSeqFrom, List.toFinset_nil] at h0
    have hro := roTree_amq_valid_of_good (by omega : 1 ≤ N) (by simp : (∅ : Finset (Fin (2 ^ w))).card ≤ N)
      h0.1 h0.2
    refine ⟨by intro x hx; simp at hx, ?_⟩
    have heq :
        (st.active i₀).filter (fun x => (st.rtree i₀ x).eval M_cat_init = true) =
          Finset.univ.filter (fun x => (extractROTree d ((D i₀).tree (.lookup x))).eval (M_init i₀) = true) := by
      ext x
      simp [st, mkEnsembleCacheStruct, M_cat_init, shiftROTree_eval_concatMem]
    rw [heq]
    exact hro.2
  have hB_le : ((Nat.clog 2 K : ℕ) : ℝ) ≤ (N : ℝ) / (β : ℝ) ^ dParam d 0 1 := by
    have hβpos : (0 : ℝ) < (β : ℝ) := by exact_mod_cast (show 0 < β by omega)
    rw [le_div_iff₀ (pow_pos hβpos _)]
    have hclog : Nat.clog 2 K ≤ β := le_trans (clog_two_le_self K) (by
      have h21 : 1 ≤ 1000000 * 21 ^ d := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
      calc K = 1 * K := (one_mul K).symm
        _ ≤ (1000000 * 21 ^ d) * K := Nat.mul_le_mul_right K h21
        _ ≤ β := hβK)
    have hde := dParam_add_eight_le_depthExp d
    have hnat : Nat.clog 2 K * β ^ dParam d 0 1 ≤ N :=
      calc Nat.clog 2 K * β ^ dParam d 0 1
          ≤ β * β ^ dParam d 0 1 := Nat.mul_le_mul_right _ hclog
        _ = β ^ (dParam d 0 1 + 1) := by rw [pow_succ']
        _ ≤ β ^ depthExp d := Nat.pow_le_pow_right (by omega) (by omega)
        _ ≤ N := hβN
    exact_mod_cast hnat
  have hKC : 1 ≤ K * C := Nat.mul_pos (by omega) (by omega)
  have hN_div_β : (N : ℝ) / (β : ℝ) ^ 1 ≤ (N : ℝ) := by
    rw [pow_one]
    exact div_le_self (Nat.cast_nonneg N) (by exact_mod_cast (show 1 ≤ β by omega))
  obtain ⟨H, hHval, _, hWin⟩ :=
    inductive_depth_lower_bound d
      (N := N) (w := w) (C := K * C) (kC := 0) (T' := T')
      (a := 0) (b := 1) (c := 0) (lam := 0) (β := β) (Λ₀ := Λ₀)
      hN hw hKC hT' hβ1 hβw hβT hΛ₀ hβN (by simpa [depthExp] using hβU)
      st N Λ₀ (by omega) hN_div_β le_rfl (by simp) le_rfl
      hB_le hΛ₀ (by simp) (by simp [Fintype.card_fin])
      ∅ (by simp) M_cat_init i₀ hInitValid P
  rcases hWin with ⟨j, hj1, hjlen, hnv⟩ | hcost_gt
  · apply hnv
    have hne : H.take j ≠ [] := by
      intro h0
      have := congrArg List.length h0
      rw [List.length_take_of_le hjlen, List.length_nil] at this
      omega
    have htake_from : IsValidBatchSeqFrom Finset.univ ∅ (H.take j) :=
      isValidBatchSeqFrom_take' Finset.univ ∅ H hHval.2.2 j
    obtain ⟨hnd, _, hset⟩ := flatten_valid_batch_seq Finset.univ ∅ (H.take j) htake_from
    have hlen_le : (H.take j).flatten.length ≤ N := by
      rw [flatten_len_eq_totalOps]
      have hsub : totalOps (H.take j) ≤ totalOps H := by
        have hsp : H = H.take j ++ H.drop j := (List.take_append_drop j H).symm
        have htot : totalOps H = totalOps (H.take j) + totalOps (H.drop j) := by
          conv_lhs => rw [hsp]
          simp [totalOps]
        omega
      exact le_trans hsub hHval.2.1
    have hmem_eq : P.memOf (H.take j) = concatMem (fun i => (runI i (H.take j)).mem) := by
      simp [OnlinePlayer.memOf, hne, P]
    have hcache_eq : P.cacheOf (H.take j) = Classical.choose (hAll (H.take j).flatten hnd hlen_le) := by
      change (if H.take j = [] then i₀ else pickCache (H.take j)) =
        Classical.choose (hAll (H.take j).flatten hnd hlen_le)
      have h1 : (if H.take j = [] then i₀ else pickCache (H.take j)) = pickCache (H.take j) := by
        split_ifs with h0
        · exact absurd h0 hne
        · rfl
      rw [h1]
      dsimp only [pickCache]
      split_ifs with h2
      · rfl
      · exact absurd ⟨hnd, hlen_le⟩ h2
    set iStar := Classical.choose (hAll (H.take j).flatten hnd hlen_le)
    have hiStar : IsGoodOnInserts (D iStar) (M_init iStar) d δ B_cc (H.take j).flatten :=
      Classical.choose_spec (hAll (H.take j).flatten hnd hlen_le)
    have hfrz := frzRun_eq_of_good (D iStar) (M_init iStar) d δ B_cc (H.take j).flatten hiStar
    have hlast := hiStar.1 (H.take j).flatten.length le_rfl
    rw [List.take_length] at hlast
    have hX_eq : seqSetState ∅ (H.take j) = (H.take j).flatten.toFinset := by
      simpa using hset.symm
    have hX_card : (seqSetState ∅ (H.take j)).card ≤ N := by
      rw [hX_eq]
      exact le_trans (List.toFinset_card_le _) hlen_le
    have hdv_j : IsDeltaValid (D iStar) δ
        (execSeqFrom (D iStar) (M_init iStar) ∅ ((H.take j).flatten.map Op.insert)).1
        (seqSetState ∅ (H.take j)) := by
      rw [hX_eq]; exact hlast.1
    have hro := roTree_amq_valid_of_good (by omega : 1 ≤ N) hX_card hdv_j hlast.2
    rw [hmem_eq, hcache_eq]
    refine ⟨?_, ?_⟩
    · intro x hx
      have hxX : x ∈ seqSetState ∅ (H.take j) := (Finset.mem_inter.mp hx).1
      simp only [st, mkEnsembleCacheStruct, shiftROTree_eval_concatMem]
      change (extractROTree d ((D iStar).tree (.lookup x))).eval (runI iStar (H.take j)).mem = true
      rw [hfrz.2.1]
      exact hro.1 x hxX
    · have heq :
          (st.active iStar).filter (fun x =>
              (st.rtree iStar x).eval (concatMem fun i => (runI i (H.take j)).mem) = true) =
            Finset.univ.filter (fun x =>
              (extractROTree d ((D iStar).tree (.lookup x))).eval
                (execSeqFrom (D iStar) (M_init iStar) ∅ ((H.take j).flatten.map Op.insert)).1 = true) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, st, mkEnsembleCacheStruct,
          shiftROTree_eval_concatMem]
        rw [hfrz.2.1]
      rw [heq]
      exact hro.2
  · -- Telescope `P.totalCost H = totCost H ≤ K * B_cc = T' * N`
    have htele : ∀ k : ℕ, k ≤ H.length → P.totalCost (H.take k) = totCost (H.take k) := by
      intro k hk
      induction k with
      | zero =>
          simp only [List.take_zero]
          change 0 = totCost []
          simp [totCost, runI, frzRun, frzInit]
      | succ k ih =>
          have htake : H.take (k + 1) = H.take k ++ [H[k]'(by omega)] :=
            List.take_succ_eq_append_getElem (by omega)
          rw [htake]
          have hsnoc := OnlinePlayer.totalCost_snoc P (H.take k) (H[k]'(by omega))
          rw [hsnoc, ih (by omega)]
          have hprev_eq : (H.take k ++ [H[k]'(by omega)]).take
              ((H.take k ++ [H[k]'(by omega)]).length - 1) = H.take k := by
            rw [List.length_append, List.length_singleton, Nat.add_sub_cancel, List.take_left]
          have hmono : totCost (H.take k) ≤ totCost (H.take k ++ [H[k]'(by omega)]) := by
            apply Finset.sum_le_sum
            intro i _
            have hrun : runI i (H.take k ++ [H[k]'(by omega)]) =
                frzRun (D i) d δ B_cc (runI i (H.take k)) (H[k]'(by omega)) := by
              dsimp only [runI]
              rw [List.flatten_append, frzRun_append]
              simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
            have hc_k : (runI i (H.take k)).cost ≤ B_cc :=
              (frzRun_props (D i) d δ B_cc (frzInit (D i) (M_init i) d δ)
                (H.take k).flatten (Nat.zero_le B_cc)).1
            rw [hrun]
            exact (frzRun_props (D i) d δ B_cc (runI i (H.take k)) (H[k]'(by omega)) hc_k).2.1
          change totCost (H.take k) +
              (totCost (H.take k ++ [H[k]'(by omega)]) -
                totCost ((H.take k ++ [H[k]'(by omega)]).take
                  ((H.take k ++ [H[k]'(by omega)]).length - 1))) =
            totCost (H.take k ++ [H[k]'(by omega)])
          rw [hprev_eq]
          omega
    have hcost_eq : P.totalCost H = totCost H := by
      simpa [List.take_length] using htele H.length le_rfl
    have htot_le : totCost H ≤ T' * N := by
      have hsum : totCost H ≤ ∑ _i : Fin K, B_cc :=
        Finset.sum_le_sum fun i _ =>
          (frzRun_props (D i) d δ B_cc (frzInit (D i) (M_init i) d δ) H.flatten
            (Nat.zero_le B_cc)).1
      simpa [Finset.sum_const, Finset.card_fin, smul_eq_mul, B_cc, T', Nat.mul_assoc] using hsum
    omega

/-! ## 3. Failure-Probability Reduction & Theorem 5(b) -/

/-- From failure probability `≤ γ < 1` over `2^R` seeds, every sequence has a succeeding witness
among the first `M₀ := ⌊γ * 2^R⌋ + 1` seeds. -/
private lemma exists_good_in_prefix {R : ℕ} {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {P : Fin (2 ^ R) → Prop}
    (hfail : ((Finset.univ.filter fun σ : Fin (2 ^ R) => ¬ P σ).card : ℝ) ≤ γ * (2 : ℝ) ^ R) :
    let M₀ : ℕ := Nat.floor (γ * (2 : ℝ) ^ R) + 1
    have hM₀_le : M₀ ≤ 2 ^ R := by
      have hlt : γ * (2 : ℝ) ^ R < ((2 ^ R : ℕ) : ℝ) := by
        have hpos : (0 : ℝ) < (2 : ℝ) ^ R := by positivity
        have := mul_lt_mul_of_pos_right hγ1 hpos
        simpa [one_mul] using this
      have hfl : Nat.floor (γ * (2 : ℝ) ^ R) < 2 ^ R :=
        (Nat.floor_lt (by positivity)).mpr hlt
      omega
    ∃ i : Fin M₀, P (Fin.castLE hM₀_le i) := by
  intro M₀ hM₀_le
  by_contra hNone
  push Not at hNone
  let img : Finset (Fin (2 ^ R)) :=
    Finset.univ.map ⟨Fin.castLE hM₀_le, Fin.castLE_injective hM₀_le⟩
  have hsub : img ⊆ Finset.univ.filter fun σ : Fin (2 ^ R) => ¬ P σ := by
    intro σ hσ
    simp only [img, Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk] at hσ
    obtain ⟨i, rfl⟩ := hσ
    simp [hNone i]
  have hcard : M₀ ≤ (Finset.univ.filter fun σ : Fin (2 ^ R) => ¬ P σ).card := by
    have := Finset.card_le_card hsub
    simpa [img] using this
  have hfl : (Finset.univ.filter fun σ : Fin (2 ^ R) => ¬ P σ).card ≤
      Nat.floor (γ * (2 : ℝ) ^ R) :=
    Nat.le_floor hfail
  omega

/-- Helper: `L ≤ eMax L a b c lam` via `a + L ≤ eMax L a b c lam`. -/
private lemma add_le_eMax (L a b c lam : ℕ) : a + L ≤ eMax L a b c lam := by
  induction L generalizing a b c lam with
  | zero => rw [eMax_zero]; omega
  | succ L ih =>
      have h1 := ih (a + 1) (b + 1) c (lamOut L a b lam)
      have h2 := eMax_out_le_eMax L a b c lam
      omega

private lemma d_le_depthExp (d : ℕ) : d ≤ depthExp d := by
  simpa [depthExp] using add_le_eMax d 0 1 0 0

private lemma depthExp_pos' (d : ℕ) : 1 ≤ depthExp d := by
  have := eMax_ge_ten d 0 1 0 0
  change 1 ≤ eMax d 0 1 0 0
  omega

/-- **Theorem 5(b) (`Ω(log N)` random-bit & failure-probability lower bound for worst-case
`≤ d`-probe lookups in linear and polynomial space `S ≤ N^c`, exact and `δ`-AMQ):**
Matches `PROOF.md` Theorem 5(b) with exponent denominator `8 * depthExp d` (stronger than
`8 * A_d` for all `d ≥ 1`). Proves all three conclusions simultaneously:
1. `(M₀ : ℝ) * T > N ^ (min 2 η / (8 * depthExp d))`,
2. `(R : ℝ) + log₂ T > (min 2 η / (8 * depthExp d)) * log₂ N`, and
3. for `γ > 0` and `T ≤ (1/2) N ^ (min 2 η / (8 * depthExp d))`,
   `R > log₂(1 / γ) + (min 2 η / (8 * depthExp d)) * log₂ N - log₂ T - 1`. -/
theorem thm5b_random_bits_worst_case_lookup
    (c η : ℝ) (d : ℕ) (w : ℕ → ℕ)
    (hc : 1 ≤ c) (hη : 0 < η) (hd : 1 ≤ d)
    (hw_lo : ∀ᶠ N : ℕ in Filter.atTop,
      ((c - 1) * (d : ℝ) + 1 + η) * Real.logb 2 (N : ℝ) ≤ (w N : ℝ))
    (hw_subpoly : Filter.Tendsto
      (fun N : ℕ => Real.logb 2 (w N : ℝ) / Real.logb 2 (N : ℝ)) Filter.atTop (nhds 0)) :
    ∃ N₀ : ℕ, 16 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ∀ S : ℕ, (S : ℝ) ≤ (N : ℝ) ^ c →
        ∀ R : ℕ, ∀ γ : ℝ, 0 ≤ γ → γ < 1 →
          ∀ T : ℝ, 1 ≤ T →
            ∀ δ : ℝ, 0 ≤ δ → δ ≤ (N : ℝ) ^ (-(((c - 1) * (d : ℝ) + η))) →
              ∀ (D : Fin (2 ^ R) → MembershipStructure (w N) S)
                (M_init : Fin (2 ^ R) → Mem (w N) S),
                (∀ ks : List (Fin (2 ^ (w N))), ks.Nodup → ks.length ≤ N →
                  ((Finset.univ.filter fun σ : Fin (2 ^ R) =>
                      ¬ IsGoodOnInserts (D σ) (M_init σ) d δ (Nat.floor (T * (N : ℝ))) ks).card : ℝ) ≤
                    γ * (2 : ℝ) ^ R) →
                let M₀ : ℕ := Nat.floor (γ * (2 : ℝ) ^ R) + 1
                let expD : ℝ := min 2 η / (8 * (depthExp d : ℝ))
                (N : ℝ) ^ expD < (M₀ : ℝ) * T ∧
                expD * Real.logb 2 (N : ℝ) < (R : ℝ) + Real.logb 2 T ∧
                (0 < γ → T ≤ (1 / 2 : ℝ) * (N : ℝ) ^ expD →
                  Real.logb 2 (1 / γ) + expD * Real.logb 2 (N : ℝ) - Real.logb 2 T - 1 < (R : ℝ)) := by
  let E : ℕ := depthExp d
  have hE_ge10 : 10 ≤ E := eMax_ge_ten d 0 1 0 0
  have hE_pos : (0 : ℝ) < (E : ℝ) := by exact_mod_cast (show 0 < E by omega)
  let α : ℝ := min 2 η
  have hα_pos : 0 < α := lt_min (by norm_num) hη
  have hα_le2 : α ≤ 2 := min_le_left _ _
  have hα_leη : α ≤ η := min_le_right _ _
  let expB : ℝ := α / (4 * (E : ℝ))
  let expD : ℝ := α / (8 * (E : ℝ))
  have hexpB_pos : 0 < expB := by positivity
  have hexpD_pos : 0 < expD := by positivity
  have hw_lt_expB : ∀ᶠ N : ℕ in Filter.atTop, (w N : ℝ) ≤ (N : ℝ) ^ (expB / 2) := by
    have hlim := (tendsto_order.mp hw_subpoly).2 (expB / 2) (by positivity)
    filter_upwards [Filter.eventually_ge_atTop 16, hlim] with N hN hsub
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hlogN : (0 : ℝ) < Real.logb 2 (N : ℝ) :=
      Real.logb_pos (by norm_num) (by exact_mod_cast (show 1 < N by omega))
    by_cases hw0 : w N = 0
    · rw [hw0]; simp; positivity
    · have hwpos : (0 : ℝ) < (w N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hw0
      have hlogw : Real.logb 2 (w N : ℝ) ≤ (expB / 2) * Real.logb 2 (N : ℝ) :=
        ((div_le_iff₀ hlogN).mp hsub.le)
      have h1 : (w N : ℝ) = (2 : ℝ) ^ (Real.logb 2 (w N : ℝ)) :=
        (Real.rpow_logb (by norm_num) (by norm_num) hwpos).symm
      have h2 : (N : ℝ) ^ (expB / 2) = (2 : ℝ) ^ ((expB / 2) * Real.logb 2 (N : ℝ)) := by
        rw [mul_comm, Real.rpow_mul (by positivity), Real.rpow_logb (by norm_num) (by norm_num) hNpos]
      rw [h1, h2]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hlogw
  have hN_pow_atTop : ∀ e : ℝ, 0 < e →
      Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ e) Filter.atTop Filter.atTop := fun e he =>
    (tendsto_rpow_atTop he).comp tendsto_natCast_atTop_atTop
  have h1 : ∀ᶠ N : ℕ in Filter.atTop, (2000000 : ℝ) ≤ (N : ℝ) ^ expB :=
    (hN_pow_atTop expB hexpB_pos).eventually_ge_atTop 2000000
  have h2 : ∀ᶠ N : ℕ in Filter.atTop,
      (4000000 : ℝ) * (21 : ℝ) ^ d ≤ (N : ℝ) ^ expD :=
    (hN_pow_atTop expD hexpD_pos).eventually_ge_atTop _
  have h3 : ∀ᶠ N : ℕ in Filter.atTop,
      (2 : ℝ) ^ (d + 1) ≤ (N : ℝ) ^ (3 * η / 8) :=
    (hN_pow_atTop (3 * η / 8) (by positivity)).eventually_ge_atTop _
  have h4 : ∀ᶠ N : ℕ in Filter.atTop, (3 : ℝ) ≤ η * Real.logb 2 (N : ℝ) := by
    have ht : Filter.Tendsto (fun N : ℕ => η * Real.logb 2 (N : ℝ)) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop hη
        (by
          have : (fun N : ℕ => Real.logb 2 (N : ℝ)) = fun N : ℕ => Real.log (N : ℝ) / Real.log 2 := rfl
          rw [this]
          exact Filter.Tendsto.atTop_div_const (Real.log_pos (by norm_num))
            (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
    exact ht.eventually_ge_atTop 3
  have h5 : ∀ᶠ N : ℕ in Filter.atTop, (2 : ℝ) ≤ (N : ℝ) ^ (expB / 2) :=
    (hN_pow_atTop (expB / 2) (by positivity)).eventually_ge_atTop 2
  have hall : ∀ᶠ N : ℕ in Filter.atTop,
      16 ≤ N ∧
      ((c - 1) * (d : ℝ) + 1 + η) * Real.logb 2 (N : ℝ) ≤ (w N : ℝ) ∧
      (w N : ℝ) ≤ (N : ℝ) ^ (expB / 2) ∧
      (2000000 : ℝ) ≤ (N : ℝ) ^ expB ∧
      (4000000 : ℝ) * (21 : ℝ) ^ d ≤ (N : ℝ) ^ expD ∧
      (2 : ℝ) ^ (d + 1) ≤ (N : ℝ) ^ (3 * η / 8) ∧
      (3 : ℝ) ≤ η * Real.logb 2 (N : ℝ) ∧
      (2 : ℝ) ≤ (N : ℝ) ^ (expB / 2) := by
    filter_upwards [Filter.eventually_ge_atTop 16, hw_lo, hw_lt_expB, h1, h2, h3, h4, h5]
      with N a1 a2 a3 a4 a5 a6 a7 a8
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp hall
  refine ⟨max 16 N₁, le_max_left _ _, fun N hNge S hS R γ hγ0 hγ1 T hT δ hδ0 hδ_le D M_init hFail => ?_⟩
  obtain ⟨hN, hw_ge, hw_le, hN_expB, hN_expD, hN_38, hη_log, hN_half⟩ :=
    hN₁ N (le_trans (le_max_right _ _) hNge)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hlogN_pos : (0 : ℝ) < Real.logb 2 (N : ℝ) :=
    Real.logb_pos (by norm_num) (by exact_mod_cast (show 1 < N by omega))
  let M₀ : ℕ := Nat.floor (γ * (2 : ℝ) ^ R) + 1
  have hM₀_pos : 1 ≤ M₀ := Nat.succ_le_succ (Nat.zero_le _)
  have hM₀_le : M₀ ≤ 2 ^ R := by
    have hlt : γ * (2 : ℝ) ^ R < ((2 ^ R : ℕ) : ℝ) := by
      have hpos : (0 : ℝ) < (2 : ℝ) ^ R := by positivity
      simpa [one_mul] using mul_lt_mul_of_pos_right hγ1 hpos
    have hfl : Nat.floor (γ * (2 : ℝ) ^ R) < 2 ^ R :=
      (Nat.floor_lt (by positivity)).mpr hlt
    omega
  -- Core inequality: `(N : ℝ) ^ expD < (M₀ : ℝ) * T`
  have hMain : (N : ℝ) ^ expD < (M₀ : ℝ) * T := by
    by_contra hLe
    push Not at hLe
    -- Embed `S ≤ N^c` into `C * N` with `C := max 1 (Nat.ceil (S / N))`
    let C : ℕ := max 1 ((S + N - 1) / N)
    have hC1 : 1 ≤ C := le_max_left _ _
    have hS_le_CN : S ≤ C * N := by
      have hq : S ≤ ((S + N - 1) / N) * N := by
        have hdiv := Nat.div_add_mod (S + N - 1) N
        have hmod := Nat.mod_lt (S + N - 1) (show 0 < N by omega)
        have hcomm : N * ((S + N - 1) / N) = ((S + N - 1) / N) * N := Nat.mul_comm _ _
        omega
      exact le_trans hq (Nat.mul_le_mul_right N (le_max_right _ _))
    have hC_ub : (C : ℝ) ≤ 2 * (N : ℝ) ^ (c - 1) := by
      have hNc1 : (1 : ℝ) ≤ (N : ℝ) ^ (c - 1) :=
        Real.one_le_rpow (by exact_mod_cast (show 1 ≤ N by omega)) (by linarith)
      dsimp only [C]
      rcases le_total 1 ((S + N - 1) / N) with hq | hq
      · rw [max_eq_right hq]
        have h1 : (((S + N - 1) / N : ℕ) : ℝ) ≤ ((S + N - 1 : ℕ) : ℝ) / (N : ℝ) :=
          Nat.cast_div_le
        have h2 : ((S + N - 1 : ℕ) : ℝ) ≤ (S : ℝ) + (N : ℝ) := by
          have : S + N - 1 ≤ S + N := by omega
          exact_mod_cast this
        have h3 : (S : ℝ) / (N : ℝ) ≤ (N : ℝ) ^ (c - 1) := by
          rw [div_le_iff₀ hNpos]
          have hpow : (N : ℝ) ^ (c - 1) * (N : ℝ) = (N : ℝ) ^ c := by
            rw [← Real.rpow_add_one hNpos.ne']; ring_nf
          linarith
        have h4 : ((S + N - 1 : ℕ) : ℝ) / (N : ℝ) ≤ (S : ℝ) / (N : ℝ) + 1 := by
          rw [div_le_iff₀ hNpos]
          have : ((S : ℝ) / (N : ℝ) + 1) * (N : ℝ) = (S : ℝ) + (N : ℝ) := by
            field_simp [hNpos.ne']
          linarith
        linarith
      · rw [max_eq_left hq]; push_cast; linarith
    -- Choose `β := Nat.floor ((N : ℝ) ^ expB)`
    let β : ℕ := Nat.floor ((N : ℝ) ^ expB)
    have hβ_le_r : (β : ℝ) ≤ (N : ℝ) ^ expB := Nat.floor_le (by positivity)
    have hβ_ge_half : (1 / 2 : ℝ) * (N : ℝ) ^ expB ≤ (β : ℝ) := by
      have hlt := Nat.lt_floor_add_one ((N : ℝ) ^ expB)
      linarith
    have hβ1 : 1000000 ≤ β := by
      have : (1000000 : ℝ) ≤ (β : ℝ) := by linarith
      exact_mod_cast this
    have hβw : w N ≤ β := by
      have hsq : (N : ℝ) ^ (expB / 2) * (N : ℝ) ^ (expB / 2) = (N : ℝ) ^ expB := by
        rw [← Real.rpow_add hNpos]; ring_nf
      have h2le : 2 * (N : ℝ) ^ (expB / 2) ≤ (N : ℝ) ^ expB := by
        have := mul_le_mul_of_nonneg_right hN_half (by positivity : 0 ≤ (N : ℝ) ^ (expB / 2))
        linarith
      have : (w N : ℝ) ≤ (β : ℝ) := by linarith
      exact_mod_cast this
    have hceilT_le : (Nat.ceil T : ℝ) ≤ 2 * T := by
      have hlt := Nat.ceil_lt_add_one (by linarith : 0 ≤ T)
      linarith
    have hsqD : (N : ℝ) ^ expD * (N : ℝ) ^ expD = (N : ℝ) ^ expB := by
      rw [← Real.rpow_add hNpos]
      congr 1; dsimp [expD, expB]; ring
    have hβ_Tceil : 1000000 * 21 ^ d * M₀ * Nat.ceil T ≤ β := by
      have hprod : (1000000 : ℝ) * (21 : ℝ) ^ d * (M₀ : ℝ) * (Nat.ceil T : ℝ) ≤ (β : ℝ) := by
        have hA : (M₀ : ℝ) * (Nat.ceil T : ℝ) ≤ 2 * ((M₀ : ℝ) * T) := by
          have := mul_le_mul_of_nonneg_left hceilT_le (by positivity : 0 ≤ (M₀ : ℝ))
          linarith
        have hB : (M₀ : ℝ) * (Nat.ceil T : ℝ) ≤ 2 * (N : ℝ) ^ expD := by linarith
        have hC' := mul_le_mul hN_expD hB (by positivity) (by positivity)
        have hD : (4000000 : ℝ) * (21 : ℝ) ^ d * (2 * (N : ℝ) ^ expD) =
            8 * ((1000000 : ℝ) * (21 : ℝ) ^ d * (N : ℝ) ^ expD) := by ring
        have hE' : (1000000 : ℝ) * (21 : ℝ) ^ d * ((M₀ : ℝ) * (Nat.ceil T : ℝ)) ≤
            (1 / 2 : ℝ) * (N : ℝ) ^ expB := by
          have h1' : (4000000 : ℝ) * (21 : ℝ) ^ d * ((M₀ : ℝ) * (Nat.ceil T : ℝ)) ≤
              (N : ℝ) ^ expD * (2 * (N : ℝ) ^ expD) := hC'
          have h2' : (N : ℝ) ^ expD * (2 * (N : ℝ) ^ expD) = 2 * (N : ℝ) ^ expB := by
            rw [← hsqD]; ring
          linarith
        linarith
      exact_mod_cast hprod
    have hβK : 1000000 * 21 ^ d * M₀ ≤ β := by
      have hc1 : 1 ≤ Nat.ceil T := Nat.one_le_iff_ne_zero.mpr (by
        intro h0
        have := Nat.le_ceil T
        rw [h0] at this; norm_num at this; linarith)
      exact le_trans (Nat.le_mul_of_pos_right _ hc1) hβ_Tceil
    have hTceil_le_Tseed : Nat.ceil T ≤ β / (1000000 * 21 ^ d * M₀) := by
      rw [Nat.le_div_iff_mul_le (by positivity)]
      rw [mul_comm]
      exact hβ_Tceil
    have hw_ceil : Nat.ceil (Real.logb 2 (N : ℝ)) + 2 ≤ w N := by
      have h1' : Real.logb 2 (N : ℝ) + 3 ≤ (w N : ℝ) := by
        have hc0 : 0 ≤ (c - 1) * (d : ℝ) := by
          have : 0 ≤ c - 1 := by linarith
          positivity
        have hcd : 0 ≤ (c - 1) * (d : ℝ) * Real.logb 2 (N : ℝ) := by positivity
        linarith
      have hcl := Nat.ceil_lt_add_one hlogN_pos.le
      have : ((Nat.ceil (Real.logb 2 (N : ℝ)) + 2 : ℕ) : ℝ) ≤ (w N : ℝ) := by
        push_cast; linarith
      exact_mod_cast this
    have hβN : β ^ E ≤ N := by
      have hr : ((β ^ E : ℕ) : ℝ) ≤ (N : ℝ) := by
        push_cast
        calc (β : ℝ) ^ E
            ≤ ((N : ℝ) ^ expB) ^ E := pow_le_pow_left₀ (by positivity) hβ_le_r E
          _ = (N : ℝ) ^ (expB * (E : ℝ)) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
          _ = (N : ℝ) ^ (α / 4) := by congr 1; dsimp [expB]; field_simp [hE_pos.ne']
          _ ≤ (N : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ N by omega)) (by linarith)
          _ = (N : ℝ) := Real.rpow_one _
      exact_mod_cast hr
    have hβ_powE_le_η2 : (β : ℝ) ^ E ≤ (N : ℝ) ^ (η / 2) := by
      calc (β : ℝ) ^ E
          ≤ ((N : ℝ) ^ expB) ^ E := pow_le_pow_left₀ (by positivity) hβ_le_r E
        _ = (N : ℝ) ^ (α / 4) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
            congr 1; dsimp [expB]; field_simp [hE_pos.ne']
        _ ≤ (N : ℝ) ^ (η / 2) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ N by omega)) (by linarith)
    have hM₀_le_expD : (M₀ : ℝ) ≤ (N : ℝ) ^ expD := by
      have : (M₀ : ℝ) ≤ (M₀ : ℝ) * T := le_mul_of_one_le_right (by positivity) hT
      linarith
    have hM₀_pow_d : (M₀ : ℝ) ^ d ≤ (N : ℝ) ^ (η / 8) := by
      have hd_le_E : (d : ℝ) ≤ (E : ℝ) := by exact_mod_cast d_le_depthExp d
      have hexp_le : expD * (d : ℝ) ≤ η / 8 := by
        dsimp [expD]
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        have := mul_le_mul hα_leη hd_le_E (by positivity) hη.le
        linarith
      calc (M₀ : ℝ) ^ d
          ≤ ((N : ℝ) ^ expD) ^ d := pow_le_pow_left₀ (by positivity) hM₀_le_expD d
        _ = (N : ℝ) ^ (expD * (d : ℝ)) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
        _ ≤ (N : ℝ) ^ (η / 8) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ N by omega)) hexp_le
    have hC_pow_d : (C : ℝ) ^ d ≤ (2 : ℝ) ^ d * (N : ℝ) ^ ((c - 1) * (d : ℝ)) := by
      calc (C : ℝ) ^ d
          ≤ (2 * (N : ℝ) ^ (c - 1)) ^ d := pow_le_pow_left₀ (by positivity) hC_ub d
        _ = (2 : ℝ) ^ d * ((N : ℝ) ^ (c - 1)) ^ d := mul_pow _ _ _
        _ = (2 : ℝ) ^ d * (N : ℝ) ^ ((c - 1) * (d : ℝ)) := by
            rw [← Real.rpow_natCast ((N : ℝ) ^ (c - 1)), ← Real.rpow_mul hNpos.le]
    have h2w_ge : (N : ℝ) ^ ((c - 1) * (d : ℝ) + 1 + η) ≤ (2 : ℝ) ^ w N := by
      have h1' : (N : ℝ) ^ ((c - 1) * (d : ℝ) + 1 + η) =
          (2 : ℝ) ^ (((c - 1) * (d : ℝ) + 1 + η) * Real.logb 2 (N : ℝ)) := by
        rw [mul_comm (((c - 1) * (d : ℝ) + 1 + η)), Real.rpow_mul (by norm_num),
          Real.rpow_logb (by norm_num) (by norm_num) hNpos]
      rw [h1', ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hw_ge
    have hΛN_le : (N : ℝ) * (1 + δ * (2 : ℝ) ^ w N / (N : ℝ)) ≤
        2 * (N : ℝ) ^ (-(((c - 1) * (d : ℝ) + η))) * (2 : ℝ) ^ w N := by
      have heq : (N : ℝ) * (1 + δ * (2 : ℝ) ^ w N / (N : ℝ)) =
          (N : ℝ) + δ * (2 : ℝ) ^ w N := by field_simp [hNpos.ne']
      rw [heq]
      have hN_le : (N : ℝ) ≤ (N : ℝ) ^ (-(((c - 1) * (d : ℝ) + η))) * (2 : ℝ) ^ w N := by
        have hmul : (N : ℝ) ^ (-(((c - 1) * (d : ℝ) + η))) *
            (N : ℝ) ^ ((c - 1) * (d : ℝ) + 1 + η) = (N : ℝ) := by
          rw [← Real.rpow_add hNpos]
          have : -((c - 1) * (d : ℝ) + η) + ((c - 1) * (d : ℝ) + 1 + η) = 1 := by ring
          rw [this, Real.rpow_one]
        calc (N : ℝ) = (N : ℝ) ^ (-(((c - 1) * (d : ℝ) + η))) *
              (N : ℝ) ^ ((c - 1) * (d : ℝ) + 1 + η) := hmul.symm
          _ ≤ (N : ℝ) ^ (-(((c - 1) * (d : ℝ) + η))) * (2 : ℝ) ^ w N :=
              mul_le_mul_of_nonneg_left h2w_ge (by positivity)
      have hδ_term : δ * (2 : ℝ) ^ w N ≤
          (N : ℝ) ^ (-(((c - 1) * (d : ℝ) + η))) * (2 : ℝ) ^ w N :=
        mul_le_mul_of_nonneg_right hδ_le (by positivity)
      linarith
    have hβU : (N : ℝ) * ((M₀ * C : ℕ) : ℝ) ^ d * (1 + δ * (2 : ℝ) ^ w N / (N : ℝ)) *
        (β : ℝ) ^ E ≤ (2 : ℝ) ^ w N := by
      have hMC : ((M₀ * C : ℕ) : ℝ) ^ d = (M₀ : ℝ) ^ d * (C : ℝ) ^ d := by
        push_cast; exact mul_pow _ _ _
      rw [hMC]
      have hr : (N : ℝ) * ((M₀ : ℝ) ^ d * (C : ℝ) ^ d) * (1 + δ * (2 : ℝ) ^ w N / (N : ℝ)) *
          (β : ℝ) ^ E =
          ((M₀ : ℝ) ^ d * (C : ℝ) ^ d * (β : ℝ) ^ E) *
            ((N : ℝ) * (1 + δ * (2 : ℝ) ^ w N / (N : ℝ))) := by ring
      rw [hr]
      have hA : (M₀ : ℝ) ^ d * (C : ℝ) ^ d * (β : ℝ) ^ E ≤
          (2 : ℝ) ^ d * (N : ℝ) ^ ((c - 1) * (d : ℝ) + 5 * η / 8) := by
        have h1' := mul_le_mul hM₀_pow_d hC_pow_d (by positivity) (by positivity)
        have h2' := mul_le_mul h1' hβ_powE_le_η2 (by positivity) (by positivity)
        have heq : (N : ℝ) ^ (η / 8) * ((2 : ℝ) ^ d * (N : ℝ) ^ ((c - 1) * (d : ℝ))) *
            (N : ℝ) ^ (η / 2) =
            (2 : ℝ) ^ d * (N : ℝ) ^ ((c - 1) * (d : ℝ) + 5 * η / 8) := by
          have : (N : ℝ) ^ (η / 8) * (N : ℝ) ^ ((c - 1) * (d : ℝ)) * (N : ℝ) ^ (η / 2) =
              (N : ℝ) ^ ((c - 1) * (d : ℝ) + 5 * η / 8) := by
            rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos]
            congr 1; ring
          rw [← this]; ring
        linarith
      have hB := mul_le_mul hA hΛN_le (by positivity) (by positivity)
      have hcomb :
          (2 : ℝ) ^ d * (N : ℝ) ^ ((c - 1) * (d : ℝ) + 5 * η / 8) *
            (2 * (N : ℝ) ^ (-(((c - 1) * (d : ℝ) + η))) * (2 : ℝ) ^ w N) =
          ((2 : ℝ) ^ (d + 1) * (N : ℝ) ^ (-(3 * η / 8))) * (2 : ℝ) ^ w N := by
        have h2p : (2 : ℝ) ^ d * 2 = (2 : ℝ) ^ (d + 1) := by rw [pow_succ]
        have hNp : (N : ℝ) ^ ((c - 1) * (d : ℝ) + 5 * η / 8) *
            (N : ℝ) ^ (-(((c - 1) * (d : ℝ) + η))) = (N : ℝ) ^ (-(3 * η / 8)) := by
          rw [← Real.rpow_add hNpos]; congr 1; ring
        calc (2 : ℝ) ^ d * (N : ℝ) ^ ((c - 1) * (d : ℝ) + 5 * η / 8) *
              (2 * (N : ℝ) ^ (-(((c - 1) * (d : ℝ) + η))) * (2 : ℝ) ^ w N)
            = ((2 : ℝ) ^ d * 2) *
              ((N : ℝ) ^ ((c - 1) * (d : ℝ) + 5 * η / 8) *
                (N : ℝ) ^ (-(((c - 1) * (d : ℝ) + η)))) * (2 : ℝ) ^ w N := by ring
          _ = ((2 : ℝ) ^ (d + 1) * (N : ℝ) ^ (-(3 * η / 8))) * (2 : ℝ) ^ w N := by
              rw [h2p, hNp]
      have hfac_le1 : (2 : ℝ) ^ (d + 1) * (N : ℝ) ^ (-(3 * η / 8)) ≤ 1 := by
        rw [Real.rpow_neg hNpos.le, mul_inv_le_iff₀ (by positivity), one_mul]
        exact hN_38
      have hfin : ((2 : ℝ) ^ (d + 1) * (N : ℝ) ^ (-(3 * η / 8))) * (2 : ℝ) ^ w N ≤
          (2 : ℝ) ^ w N := by
        simpa [one_mul] using mul_le_mul_of_nonneg_right hfac_le1 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ w N)
      linarith
    -- Build embedded `M₀`-ensemble and invoke Theorem 5(a)
    let D' : Fin M₀ → MembershipStructure (w N) (C * N) :=
      fun i => embedStructure hS_le_CN (D (Fin.castLE hM₀_le i))
    let M' : Fin M₀ → Mem (w N) (C * N) :=
      fun i => padMem_embed hS_le_CN (M_init (Fin.castLE hM₀_le i))
    obtain ⟨ks, hnd, hlen, hBad⟩ :=
      thm5a_ensemble_cell_changes N (w N) C M₀ d β δ hN hw_ceil hC1 hM₀_pos hd hδ0
        hβ1 hβw hβK hβN hβU D' M'
    obtain ⟨i, hiGood⟩ := exists_good_in_prefix hγ0 hγ1 (hFail ks hnd hlen)
    have hfl_le : Nat.floor (T * (N : ℝ)) ≤ (β / (1000000 * 21 ^ d * M₀)) * N := by
      have h1' : T * (N : ℝ) ≤ ((Nat.ceil T * N : ℕ) : ℝ) := by
        push_cast
        exact mul_le_mul_of_nonneg_right (Nat.le_ceil T) hNpos.le
      have h2' : Nat.floor (T * (N : ℝ)) ≤ Nat.ceil T * N :=
        Nat.floor_le_of_le h1'
      exact le_trans h2' (Nat.mul_le_mul_right N hTceil_le_Tseed)
    have hiGood' : IsGoodOnInserts (D' i) (M' i) d δ ((β / (1000000 * 21 ^ d * M₀)) * N) ks := by
      rw [isGoodOnInserts_embed]
      exact ⟨hiGood.1, le_trans hiGood.2 hfl_le⟩
    exact hBad i hiGood'
  refine ⟨hMain, ?_, ?_⟩
  · -- Consequence (1): `expD * log₂ N < R + log₂ T`
    have hM₀_r : (M₀ : ℝ) ≤ (2 : ℝ) ^ R := by exact_mod_cast hM₀_le
    have hlt : (N : ℝ) ^ expD < (2 : ℝ) ^ R * T := lt_of_lt_of_le hMain
      (mul_le_mul_of_nonneg_right hM₀_r (by linarith))
    have hlog := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity) hlt
    rw [Real.logb_rpow_eq_mul_logb_of_pos hNpos,
      Real.logb_mul (by positivity) (by linarith),
      Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at hlog
    exact hlog
  · -- Consequence (2): for `γ > 0` and `T ≤ (1/2) N^expD`, `R > log₂(1/γ) + expD * log₂ N - log₂ T - 1`
    intro hγ_pos hT_le
    have hM₀_gt2 : (2 : ℝ) < (M₀ : ℝ) := by
      have h1' : (M₀ : ℝ) * T ≤ (M₀ : ℝ) * ((1 / 2 : ℝ) * (N : ℝ) ^ expD) :=
        mul_le_mul_of_nonneg_left hT_le (by positivity)
      have h2' : (N : ℝ) ^ expD < (M₀ : ℝ) * ((1 / 2 : ℝ) * (N : ℝ) ^ expD) := lt_of_lt_of_le hMain h1'
      have hpos : (0 : ℝ) < (N : ℝ) ^ expD := by positivity
      nlinarith
    have hM₀_ge3 : 3 ≤ M₀ := by
      have : (2 : ℕ) < M₀ := by exact_mod_cast hM₀_gt2
      omega
    have hγ2R_ge : (1 / 2 : ℝ) * (M₀ : ℝ) ≤ γ * (2 : ℝ) ^ R := by
      have hfl : (Nat.floor (γ * (2 : ℝ) ^ R) : ℝ) ≤ γ * (2 : ℝ) ^ R :=
        Nat.floor_le (by positivity)
      have hM₀_eq : (M₀ : ℝ) = (Nat.floor (γ * (2 : ℝ) ^ R) : ℝ) + 1 := by
        dsimp [M₀]; push_cast; rfl
      have hM3 : (3 : ℝ) ≤ (M₀ : ℝ) := by exact_mod_cast hM₀_ge3
      linarith
    have hlt : (N : ℝ) ^ expD < 2 * γ * (2 : ℝ) ^ R * T := by
      have hmul := mul_le_mul_of_nonneg_right hγ2R_ge (by linarith : 0 ≤ T)
      linarith
    have hlog := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity) hlt
    rw [Real.logb_rpow_eq_mul_logb_of_pos hNpos] at hlog
    have hrhs : Real.logb 2 (2 * γ * (2 : ℝ) ^ R * T) =
        1 + Real.logb 2 γ + (R : ℝ) + Real.logb 2 T := by
      rw [Real.logb_mul (by positivity) (by linarith),
        Real.logb_mul (by positivity) (by positivity),
        Real.logb_mul (by norm_num) hγ_pos.ne',
        Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2),
        Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
    have hinv : Real.logb 2 (1 / γ) = -Real.logb 2 γ := by
      rw [one_div, Real.logb_inv]
    rw [hrhs] at hlog
    linarith

/-! ## 4. Theorem 5(c): Sublogarithmic-Randomness Lookup Trade-Off -/

private lemma depthExp_le_two_pow_eight (d : ℕ) : (depthExp d : ℝ) ≤ (2 : ℝ) ^ (8 * 2 ^ d) := by
  have h1 : depthExp d ≤ 128 ^ (2 ^ d) := depthExp_le_thm d
  have h2 : 128 ^ (2 ^ d) ≤ 2 ^ (8 * 2 ^ d) := by
    have h128 : 128 = 2 ^ 7 := by norm_num
    rw [h128, ← Nat.pow_mul]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  exact_mod_cast le_trans h1 h2

private lemma logb_le_self_pos {x : ℝ} (hx : 0 < x) : Real.logb 2 x ≤ x := by
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_lt1 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  rw [Real.logb, div_le_iff₀ (Real.log_pos (by norm_num))]
  have hln2 := Real.log_le_sub_one_of_pos (div_pos hx (by norm_num : (0 : ℝ) < 2))
  rw [Real.log_div hx.ne' (by norm_num)] at hln2
  have hm := mul_le_mul_of_nonneg_left hlog2.le hx.le
  linarith

private lemma logb_logb_le_two_rpow_quarter {Q : ℝ} (hQ : ((2 ^ 64 : ℕ) : ℝ) ≤ Q) :
    Real.logb 2 (Real.logb 2 Q) ≤ 4 * Q ^ (1 / 4 : ℝ) := by
  have hQpos : 0 < Q := lt_of_lt_of_le (by norm_num) hQ
  have hlogQ_pos : 0 < Real.logb 2 Q := by
    have h2 : (2 : ℝ) ≤ Q := le_trans (by norm_num) hQ
    have : (1 : ℝ) ≤ Real.logb 2 Q := by
      calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
        _ ≤ Real.logb 2 Q := Real.logb_le_logb_of_le (by norm_num) (by norm_num) h2
    linarith
  have h1 : Real.logb 2 (Real.logb 2 Q) ≤ Real.logb 2 Q := logb_le_self_pos hlogQ_pos
  have h2 : Real.logb 2 Q ≤ 4 * Q ^ (1 / 4 : ℝ) := by
    have hqpos : 0 < Q ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hQpos _
    have hpow : (Q ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = Q := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hQpos.le]
      norm_num
    have hlog := logb_le_self_pos hqpos
    have hlog4 : Real.logb 2 Q = 4 * Real.logb 2 (Q ^ (1 / 4 : ℝ)) := by
      conv_lhs => rw [← hpow]
      rw [Real.logb_pow]; push_cast; rfl
    linarith
  linarith

/-- **Theorem 5(c) (Growing-`d` / Sublogarithmic-Randomness Lookup Trade-Off):**
For `w = 2 ⌈log₂ N⌉` and linear space `S ≤ C * N`, whenever the randomness-adjusted headroom
`Q_rand := min(log₂ N, amqLogM N w δ) / (log₂ (M₀ * T) + log₂ w)` satisfies
`Q_rand ≥ max(2^64, (32 log₂ C)^2)`, every randomized structure using `R` random bits with
failure probability `≤ γ` for `(d, δ, ⌊T * N⌋)`-goodness must have
`d > (1/2) log₂ (log₂ Q_rand) - 3`. -/
theorem thm5c_sublog_randomness_lookup_tradeoff
    (C : ℕ) (hC : 1 ≤ C) :
    ∃ N₀ : ℕ, 16 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      let w : ℕ := 2 * Nat.ceil (Real.logb 2 (N : ℝ))
      ∀ S : ℕ, S ≤ C * N →
        ∀ R : ℕ, ∀ γ : ℝ, 0 ≤ γ → γ < 1 →
          ∀ T : ℝ, 1 ≤ T →
            ∀ d : ℕ, 1 ≤ d →
              ∀ δ : ℝ, 0 ≤ δ →
                let M₀ : ℕ := Nat.floor (γ * (2 : ℝ) ^ R) + 1
                let Q_rand : ℝ :=
                  min (Real.logb 2 (N : ℝ)) (amqLogM N w δ) /
                    (Real.logb 2 ((M₀ : ℝ) * T) + Real.logb 2 (w : ℝ))
                max (((2 ^ 64 : ℕ) : ℝ)) ((32 * Real.logb 2 (C : ℝ)) ^ (2 : ℕ)) ≤ Q_rand →
                ∀ (D : Fin (2 ^ R) → MembershipStructure w S)
                  (M_init : Fin (2 ^ R) → Mem w S),
                  (∀ ks : List (Fin (2 ^ w)), ks.Nodup → ks.length ≤ N →
                    ((Finset.univ.filter fun σ : Fin (2 ^ R) =>
                        ¬ IsGoodOnInserts (D σ) (M_init σ) d δ (Nat.floor (T * (N : ℝ))) ks).card : ℝ) ≤
                      γ * (2 : ℝ) ^ R) →
                  (1 / 2 : ℝ) * Real.logb 2 (Real.logb 2 Q_rand) - 3 < (d : ℝ) := by
  let w : ℕ → ℕ := fun N => 2 * Nat.ceil (Real.logb 2 (N : ℝ))
  have hlogN_atTop : Filter.Tendsto (fun N : ℕ => Real.logb 2 (N : ℝ)) Filter.atTop Filter.atTop := by
    have : (fun N : ℕ => Real.logb 2 (N : ℝ)) = fun N : ℕ => Real.log (N : ℝ) / Real.log 2 := rfl
    rw [this]
    exact Filter.Tendsto.atTop_div_const (Real.log_pos (by norm_num))
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have h1 : ∀ᶠ N : ℕ in Filter.atTop, (1000000 : ℝ) ≤ Real.logb 2 (N : ℝ) :=
    hlogN_atTop.eventually_ge_atTop 1000000
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (Filter.eventually_ge_atTop 16 |>.and h1)
  refine ⟨max 16 N₁, le_max_left _ _, fun N hNge S hS R γ hγ0 hγ1 T hT d hd δ hδ hQ D M_init hFail => ?_⟩
  obtain ⟨hN, hlogN_big⟩ := hN₁ N (le_trans (le_max_right _ _) hNge)
  by_contra hd_le
  push Not at hd_le
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  let M₀ : ℕ := Nat.floor (γ * (2 : ℝ) ^ R) + 1
  have hM₀_pos : 1 ≤ M₀ := Nat.succ_le_succ (Nat.zero_le _)
  have hM₀_le : M₀ ≤ 2 ^ R := by
    have hlt : γ * (2 : ℝ) ^ R < ((2 ^ R : ℕ) : ℝ) := by
      have hpos : (0 : ℝ) < (2 : ℝ) ^ R := by positivity
      simpa [one_mul] using mul_lt_mul_of_pos_right hγ1 hpos
    have hfl : Nat.floor (γ * (2 : ℝ) ^ R) < 2 ^ R := (Nat.floor_lt (by positivity)).mpr hlt
    omega
  have hw_ge_2log : 2 * Real.logb 2 (N : ℝ) ≤ (w N : ℝ) := by
    dsimp [w]; push_cast; linarith [Nat.le_ceil (Real.logb 2 (N : ℝ))]
  have hw_ge1e6 : 1000000 ≤ w N := by
    have : (1000000 : ℝ) ≤ (w N : ℝ) := by linarith
    exact_mod_cast this
  have hw_ceil : Nat.ceil (Real.logb 2 (N : ℝ)) + 2 ≤ w N := by
    have h4 : 4 ≤ Nat.ceil (Real.logb 2 (N : ℝ)) := by
      have : (4 : ℝ) ≤ (Nat.ceil (Real.logb 2 (N : ℝ)) : ℝ) :=
        le_trans (by linarith) (Nat.le_ceil _)
      exact_mod_cast this
    dsimp [w]; omega
  have hlogw_ge1 : (1 : ℝ) ≤ Real.logb 2 (w N : ℝ) := by
    calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
      _ ≤ Real.logb 2 (w N : ℝ) :=
          Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast (show 2 ≤ w N by omega))
  have hM₀T_ge1 : (1 : ℝ) ≤ (M₀ : ℝ) * T := by
    have h1' : (1 : ℝ) ≤ (M₀ : ℝ) := by exact_mod_cast hM₀_pos
    nlinarith
  have hlogMT_nn : 0 ≤ Real.logb 2 ((M₀ : ℝ) * T) :=
    Real.logb_nonneg (by norm_num) hM₀T_ge1
  let den : ℝ := Real.logb 2 ((M₀ : ℝ) * T) + Real.logb 2 (w N : ℝ)
  have hden_ge1 : (1 : ℝ) ≤ den := by dsimp [den]; linarith
  let M_log : ℝ := amqLogM N (w N) δ
  let Q_rand : ℝ := min (Real.logb 2 (N : ℝ)) M_log / den
  have hQ64 : ((2 ^ 64 : ℕ) : ℝ) ≤ Q_rand := le_trans (le_max_left _ _) hQ
  have hQC : (32 * Real.logb 2 (C : ℝ)) ^ (2 : ℕ) ≤ Q_rand := le_trans (le_max_right _ _) hQ
  have hQpos : 0 < Q_rand := lt_of_lt_of_le (by norm_num) hQ64
  have hmin_ge_Q : Q_rand * den = min (Real.logb 2 (N : ℝ)) M_log :=
    div_mul_cancel₀ _ (by linarith)
  have hlogQ_ge64 : (64 : ℝ) ≤ Real.logb 2 Q_rand := by
    have h264 : ((2 ^ 64 : ℕ) : ℝ) = (2 : ℝ) ^ (64 : ℕ) := by norm_num
    calc (64 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (64 : ℕ)) := by
          rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]; norm_num
      _ ≤ Real.logb 2 Q_rand :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity) (by rwa [← h264])
  -- Bound `depthExp d ≤ Q_rand ^ (1 / 8)`
  have hEd_le : (depthExp d : ℝ) ≤ Q_rand ^ (1 / 8 : ℝ) := by
    have h2d : (2 : ℝ) ^ d ≤ (1 / 8 : ℝ) * Real.sqrt (Real.logb 2 Q_rand) := by
      have h1' : (2 : ℝ) ^ (d : ℝ) ≤ (2 : ℝ) ^ ((1 / 2 : ℝ) * Real.logb 2 (Real.logb 2 Q_rand) - 3) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hd_le
      rw [Real.rpow_natCast] at h1'
      have h2' : (2 : ℝ) ^ ((1 / 2 : ℝ) * Real.logb 2 (Real.logb 2 Q_rand) - 3) =
          (1 / 8 : ℝ) * Real.sqrt (Real.logb 2 Q_rand) := by
        rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2),
          show (2 : ℝ) ^ (3 : ℝ) = 8 by norm_num,
          div_eq_mul_inv, mul_comm, ← one_div]
        congr 1
        rw [mul_comm (1 / 2 : ℝ), Real.rpow_mul (by norm_num),
          Real.rpow_logb (by norm_num) (by norm_num) (by linarith),
          Real.sqrt_eq_rpow]
      linarith
    have hsqrt_le : Real.sqrt (Real.logb 2 Q_rand) ≤ (1 / 8 : ℝ) * Real.logb 2 Q_rand := by
      have hsq : Real.sqrt (Real.logb 2 Q_rand) * Real.sqrt (Real.logb 2 Q_rand) = Real.logb 2 Q_rand :=
        Real.mul_self_sqrt (by linarith)
      have hge8 : (8 : ℝ) ≤ Real.sqrt (Real.logb 2 Q_rand) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 8)]
        exact Real.sqrt_le_sqrt (by norm_num; linarith)
      have hm := mul_le_mul_of_nonneg_right hge8 (Real.sqrt_nonneg (Real.logb 2 Q_rand))
      linarith
    have h8_2d : (8 : ℝ) * (2 : ℝ) ^ d ≤ (1 / 8 : ℝ) * Real.logb 2 Q_rand := by linarith
    calc (depthExp d : ℝ)
        ≤ (2 : ℝ) ^ (8 * 2 ^ d) := depthExp_le_two_pow_eight d
      _ = (2 : ℝ) ^ ((8 : ℝ) * (2 : ℝ) ^ d) := by rw [← Real.rpow_natCast]; push_cast; rfl
      _ ≤ (2 : ℝ) ^ ((1 / 8 : ℝ) * Real.logb 2 Q_rand) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) h8_2d
      _ = Q_rand ^ (1 / 8 : ℝ) := by
          rw [mul_comm, Real.rpow_mul (by norm_num),
            Real.rpow_logb (by norm_num) (by norm_num) hQpos]
  -- Choose `β := max (w N ^ 2) (1000000 * 21 ^ d * M₀ * Nat.ceil T)`
  let β : ℕ := max (w N ^ 2) (1000000 * 21 ^ d * M₀ * Nat.ceil T)
  have hβ1 : 1000000 ≤ β := by
    have : 1000000 ≤ w N ^ 2 := by nlinarith
    exact le_trans this (le_max_left _ _)
  have hβw : w N ≤ β := by
    have : w N ≤ w N ^ 2 := by nlinarith
    exact le_trans this (le_max_left _ _)
  have hβ_Tceil : 1000000 * 21 ^ d * M₀ * Nat.ceil T ≤ β := le_max_right _ _
  have hβK : 1000000 * 21 ^ d * M₀ ≤ β := by
    have hc1 : 1 ≤ Nat.ceil T := Nat.one_le_iff_ne_zero.mpr (by
      intro h0; have := Nat.le_ceil T; rw [h0] at this; norm_num at this; linarith)
    exact le_trans (Nat.le_mul_of_pos_right _ hc1) hβ_Tceil
  have hTceil_le_Tseed : Nat.ceil T ≤ β / (1000000 * 21 ^ d * M₀) := by
    rw [Nat.le_div_iff_mul_le (by positivity), mul_comm]
    exact hβ_Tceil
  -- Upper bound `β ≤ (w N)^5 * (M₀ * T)` so `log₂ β ≤ 5 * den`
  have h21d_le : (21 : ℝ) ^ d ≤ (w N : ℝ) ^ (3 : ℕ) := by
    have hlogQ_le_w : Real.logb 2 Q_rand ≤ (w N : ℝ) := by
      have hQ_le_logN : Q_rand ≤ Real.logb 2 (N : ℝ) := by
        have hmin_nn : 0 ≤ min (Real.logb 2 (N : ℝ)) M_log := by
          rw [← hmin_ge_Q]; exact mul_nonneg hQpos.le (by linarith)
        calc Q_rand ≤ min (Real.logb 2 (N : ℝ)) M_log := div_le_self hmin_nn hden_ge1
          _ ≤ Real.logb 2 (N : ℝ) := min_le_left _ _
      have h1' : Real.logb 2 Q_rand ≤ Q_rand := logb_le_self_pos hQpos
      linarith
    have h21_lt : (21 : ℝ) ≤ (2 : ℝ) ^ (5 : ℕ) := by norm_num
    have h5d : (5 : ℝ) * (d : ℝ) ≤ (5 / 2 : ℝ) * Real.logb 2 (Real.logb 2 Q_rand) := by linarith
    have hpow2 : (21 : ℝ) ^ d ≤ (Real.logb 2 Q_rand) ^ (5 / 2 : ℝ) := by
      calc (21 : ℝ) ^ d
          ≤ ((2 : ℝ) ^ (5 : ℕ)) ^ d := pow_le_pow_left₀ (by norm_num) h21_lt d
        _ = (2 : ℝ) ^ ((5 : ℝ) * (d : ℝ)) := by
            rw [← pow_mul, ← Real.rpow_natCast]; push_cast; rfl
        _ ≤ (2 : ℝ) ^ ((5 / 2 : ℝ) * Real.logb 2 (Real.logb 2 Q_rand)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) h5d
        _ = (Real.logb 2 Q_rand) ^ (5 / 2 : ℝ) := by
            rw [mul_comm, Real.rpow_mul (by norm_num),
              Real.rpow_logb (by norm_num) (by norm_num) (by linarith)]
    have hw_ge1 : (1 : ℝ) ≤ (w N : ℝ) := by exact_mod_cast (show 1 ≤ w N by omega)
    calc (21 : ℝ) ^ d
        ≤ (Real.logb 2 Q_rand) ^ (5 / 2 : ℝ) := hpow2
      _ ≤ (w N : ℝ) ^ (5 / 2 : ℝ) :=
          Real.rpow_le_rpow (by linarith) hlogQ_le_w (by norm_num)
      _ ≤ (w N : ℝ) ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le hw_ge1 (by norm_num)
      _ = (w N : ℝ) ^ (3 : ℕ) := Real.rpow_natCast _ 3
  have hβ_ub : (β : ℝ) ≤ (w N : ℝ) ^ (5 : ℕ) * ((M₀ : ℝ) * T) := by
    have hw_ge2 : (2 : ℝ) ≤ (w N : ℝ) := by exact_mod_cast (show 2 ≤ w N by omega)
    have hceilT : (Nat.ceil T : ℝ) ≤ 2 * T := by linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ T)]
    have hw1e6 : (1000000 : ℝ) ≤ (w N : ℝ) := by exact_mod_cast hw_ge1e6
    dsimp [β]
    push_cast
    apply max_le
    · have h1' : (w N : ℝ) ^ (2 : ℕ) ≤ (w N : ℝ) ^ (5 : ℕ) :=
        pow_le_pow_right₀ (by linarith) (by omega)
      have h2' := mul_le_mul_of_nonneg_left hM₀T_ge1 (by positivity : 0 ≤ (w N : ℝ) ^ (5 : ℕ))
      linarith
    · have h1' : (1000000 : ℝ) * (21 : ℝ) ^ d ≤ (w N : ℝ) ^ (4 : ℕ) := by
        have := mul_le_mul hw1e6 h21d_le (by positivity) (by positivity)
        have heq : (w N : ℝ) * (w N : ℝ) ^ (3 : ℕ) = (w N : ℝ) ^ (4 : ℕ) := by ring
        linarith
      have h2' : (2 : ℝ) * (w N : ℝ) ^ (4 : ℕ) ≤ (w N : ℝ) ^ (5 : ℕ) := by
        have := mul_le_mul_of_nonneg_right hw_ge2 (by positivity : 0 ≤ (w N : ℝ) ^ (4 : ℕ))
        have heq : (w N : ℝ) * (w N : ℝ) ^ (4 : ℕ) = (w N : ℝ) ^ (5 : ℕ) := by ring
        linarith
      have h3' : (M₀ : ℝ) * (Nat.ceil T : ℝ) ≤ 2 * ((M₀ : ℝ) * T) := by
        have := mul_le_mul_of_nonneg_left hceilT (by positivity : 0 ≤ (M₀ : ℝ))
        linarith
      have h4' := mul_le_mul h1' h3' (by positivity) (by positivity)
      have h5' := mul_le_mul_of_nonneg_right h2' (by positivity : 0 ≤ (M₀ : ℝ) * T)
      linarith
  have hlogβ_le : Real.logb 2 (β : ℝ) ≤ 5 * den := by
    have hβpos : (0 : ℝ) < (β : ℝ) := by exact_mod_cast (show 0 < β by omega)
    have h1' := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hβpos hβ_ub
    rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow] at h1'
    push_cast at h1'
    dsimp [den]
    linarith
  -- Bound `depthExp d * log₂ β ≤ (1/4) * min(log₂ N, M_log)`
  have hQ78 : (20 : ℝ) ≤ Q_rand ^ (7 / 8 : ℝ) := by
    have h264 : ((2 ^ 64 : ℕ) : ℝ) = (2 : ℝ) ^ (64 : ℝ) := by norm_num
    have h1' : ((2 ^ 64 : ℕ) : ℝ) ^ (7 / 8 : ℝ) ≤ Q_rand ^ (7 / 8 : ℝ) :=
      Real.rpow_le_rpow (by norm_num) hQ64 (by norm_num)
    have h2' : ((2 ^ 64 : ℕ) : ℝ) ^ (7 / 8 : ℝ) = (2 : ℝ) ^ (56 : ℕ) := by
      rw [h264, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast]; norm_num
    have h3' : (20 : ℝ) ≤ (2 : ℝ) ^ (56 : ℕ) := by norm_num
    linarith
  have hEd_logβ : (depthExp d : ℝ) * Real.logb 2 (β : ℝ) ≤
      (1 / 4 : ℝ) * min (Real.logb 2 (N : ℝ)) M_log := by
    have h1' : (depthExp d : ℝ) * Real.logb 2 (β : ℝ) ≤ Q_rand ^ (1 / 8 : ℝ) * (5 * den) :=
      mul_le_mul hEd_le hlogβ_le (Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ β by omega)))
        (by positivity)
    have hsplit : Q_rand ^ (1 / 8 : ℝ) * Q_rand ^ (7 / 8 : ℝ) = Q_rand := by
      rw [← Real.rpow_add hQpos]; norm_num
    have h2' : 5 * Q_rand ^ (1 / 8 : ℝ) ≤ (1 / 4 : ℝ) * Q_rand := by
      have hm := mul_le_mul_of_nonneg_left hQ78 (by positivity : 0 ≤ Q_rand ^ (1 / 8 : ℝ))
      linarith
    have h3' := mul_le_mul_of_nonneg_right h2' (by linarith : 0 ≤ den)
    linarith
  have hβN : β ^ depthExp d ≤ N := by
    have h1' : (depthExp d : ℝ) * Real.logb 2 (β : ℝ) ≤ Real.logb 2 (N : ℝ) :=
      le_trans hEd_logβ (by linarith [min_le_left (Real.logb 2 (N : ℝ)) M_log])
    have hβpos : (0 : ℝ) < (β : ℝ) := by exact_mod_cast (show 0 < β by omega)
    have hr : ((β ^ depthExp d : ℕ) : ℝ) ≤ (N : ℝ) := by
      push_cast
      have hl : (β : ℝ) ^ depthExp d = (2 : ℝ) ^ ((depthExp d : ℝ) * Real.logb 2 (β : ℝ)) := by
        rw [mul_comm, Real.rpow_mul (by norm_num),
          Real.rpow_logb (by norm_num) (by norm_num) hβpos, Real.rpow_natCast]
      have hr' : (N : ℝ) = (2 : ℝ) ^ Real.logb 2 (N : ℝ) :=
        (Real.rpow_logb (by norm_num) (by norm_num) hNpos).symm
      rw [hl, hr']
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) h1'
    exact_mod_cast hr
  -- Bound `d * log₂ M₀ ≤ (1/4) M_log` and `d * log₂ C ≤ (1/8) M_log`
  have hd_logM₀ : (d : ℝ) * Real.logb 2 (M₀ : ℝ) ≤ (1 / 4 : ℝ) * M_log := by
    have hM₀_le_β : (M₀ : ℝ) ≤ (β : ℝ) := by
      have : M₀ ≤ β := le_trans (Nat.le_mul_of_pos_left M₀ (by positivity)) hβK
      exact_mod_cast this
    have hlogM₀_le : Real.logb 2 (M₀ : ℝ) ≤ Real.logb 2 (β : ℝ) :=
      Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hM₀_pos) hM₀_le_β
    have hd_le_E : (d : ℝ) ≤ (depthExp d : ℝ) := by exact_mod_cast d_le_depthExp d
    have h1' := mul_le_mul hd_le_E hlogM₀_le
      (Real.logb_nonneg (by norm_num) (by exact_mod_cast hM₀_pos)) (by positivity)
    exact le_trans h1' (le_trans hEd_logβ (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)))
  have hd_logC : (d : ℝ) * Real.logb 2 (C : ℝ) ≤ (1 / 8 : ℝ) * M_log := by
    have hlogC_nn : 0 ≤ Real.logb 2 (C : ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast hC)
    have hC_sqrt : 32 * Real.logb 2 (C : ℝ) ≤ Real.sqrt Q_rand := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 32 * Real.logb 2 (C : ℝ))]
      exact Real.sqrt_le_sqrt hQC
    have hd_q : (d : ℝ) ≤ 2 * Q_rand ^ (1 / 4 : ℝ) := by
      have hll := logb_logb_le_two_rpow_quarter hQ64
      linarith
    have hQ34_le : Q_rand ^ (1 / 4 : ℝ) * Real.sqrt Q_rand ≤ Q_rand := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hQpos]
      have hQ1 : (1 : ℝ) ≤ Q_rand := le_trans (by norm_num) hQ64
      calc Q_rand ^ ((1 / 4 : ℝ) + 1 / 2)
          ≤ Q_rand ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hQ1 (by norm_num)
        _ = Q_rand := Real.rpow_one _
    have h1' : (d : ℝ) * (32 * Real.logb 2 (C : ℝ)) ≤ 2 * Q_rand := by
      have hm := mul_le_mul hd_q hC_sqrt (by positivity) (by positivity)
      linarith
    have hQ_le_Mlog : Q_rand ≤ M_log := by
      calc Q_rand ≤ min (Real.logb 2 (N : ℝ)) M_log := by
            rw [← hmin_ge_Q]; exact le_mul_of_one_le_right hQpos.le hden_ge1
        _ ≤ M_log := min_le_right _ _
    linarith
  have hMlog_ge64 : (64 : ℝ) ≤ M_log := by
    have h1' : Q_rand ≤ M_log := by
      calc Q_rand ≤ min (Real.logb 2 (N : ℝ)) M_log := by
            rw [← hmin_ge_Q]; exact le_mul_of_one_le_right hQpos.le hden_ge1
        _ ≤ M_log := min_le_right _ _
    have h2' : (64 : ℝ) ≤ ((2 ^ 64 : ℕ) : ℝ) := by norm_num
    linarith
  -- Check `hβU`: `N * (M₀ * C)^d * Λ * β ^ depthExp d ≤ 2 ^ w N`
  have hΛN_le : (N : ℝ) * (1 + δ * (2 : ℝ) ^ w N / (N : ℝ)) ≤
      2 * (2 : ℝ) ^ ((w N : ℝ) - M_log) := by
    have heq : (N : ℝ) * (1 + δ * (2 : ℝ) ^ w N / (N : ℝ)) =
        (N : ℝ) + δ * (2 : ℝ) ^ w N := by field_simp [hNpos.ne']
    rw [heq]
    have hMlog_le_wN : M_log ≤ (w N : ℝ) - Real.logb 2 (N : ℝ) := by
      dsimp [M_log, amqLogM]
      split_ifs
      · exact le_rfl
      · exact min_le_left _ _
    have hN_le : (N : ℝ) ≤ (2 : ℝ) ^ ((w N : ℝ) - M_log) := by
      have h1' : (N : ℝ) = (2 : ℝ) ^ Real.logb 2 (N : ℝ) :=
        (Real.rpow_logb (by norm_num) (by norm_num) hNpos).symm
      rw [h1']
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hδ_le : δ * (2 : ℝ) ^ w N ≤ (2 : ℝ) ^ ((w N : ℝ) - M_log) := by
      by_cases hδ0 : δ = 0
      · rw [hδ0, zero_mul]; positivity
      · have hδpos : 0 < δ := lt_of_le_of_ne hδ (Ne.symm hδ0)
        have hMlog_le_δ : M_log ≤ Real.logb 2 (1 / δ) := by
          dsimp [M_log, amqLogM]
          rw [ite_eq_right (fun h => absurd h (not_le.mpr hδpos))]
          exact min_le_right _ _
        have hδ_eq : δ = (2 : ℝ) ^ (-Real.logb 2 (1 / δ)) := by
          rw [one_div, Real.logb_inv, neg_neg,
            Real.rpow_logb (by norm_num) (by norm_num) hδpos]
        have h1' : δ * (2 : ℝ) ^ w N = (2 : ℝ) ^ ((w N : ℝ) - Real.logb 2 (1 / δ)) := by
          conv_lhs => rw [hδ_eq, ← Real.rpow_natCast, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          congr 1; ring
        rw [h1']
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    linarith
  have hβU : (N : ℝ) * ((M₀ * C : ℕ) : ℝ) ^ d * (1 + δ * (2 : ℝ) ^ w N / (N : ℝ)) *
      (β : ℝ) ^ depthExp d ≤ (2 : ℝ) ^ w N := by
    have hMC_pow : ((M₀ * C : ℕ) : ℝ) ^ d * (β : ℝ) ^ depthExp d ≤
        (2 : ℝ) ^ ((5 / 8 : ℝ) * M_log) := by
      have hβpos : (0 : ℝ) < (β : ℝ) := by exact_mod_cast (show 0 < β by omega)
      have hM₀_r : (0 : ℝ) < (M₀ : ℝ) := by exact_mod_cast hM₀_pos
      have hC_r : (0 : ℝ) < (C : ℝ) := by exact_mod_cast hC
      have hl : ((M₀ * C : ℕ) : ℝ) ^ d * (β : ℝ) ^ depthExp d =
          (2 : ℝ) ^ ((d : ℝ) * Real.logb 2 (M₀ : ℝ) + (d : ℝ) * Real.logb 2 (C : ℝ) +
            (depthExp d : ℝ) * Real.logb 2 (β : ℝ)) := by
        rw [Real.rpow_add (by norm_num), Real.rpow_add (by norm_num)]
        have h1' : (2 : ℝ) ^ ((d : ℝ) * Real.logb 2 (M₀ : ℝ)) = (M₀ : ℝ) ^ d := by
          rw [mul_comm, Real.rpow_mul (by norm_num),
            Real.rpow_logb (by norm_num) (by norm_num) hM₀_r, Real.rpow_natCast]
        have h2' : (2 : ℝ) ^ ((d : ℝ) * Real.logb 2 (C : ℝ)) = (C : ℝ) ^ d := by
          rw [mul_comm, Real.rpow_mul (by norm_num),
            Real.rpow_logb (by norm_num) (by norm_num) hC_r, Real.rpow_natCast]
        have h3' : (2 : ℝ) ^ ((depthExp d : ℝ) * Real.logb 2 (β : ℝ)) = (β : ℝ) ^ depthExp d := by
          rw [mul_comm, Real.rpow_mul (by norm_num),
            Real.rpow_logb (by norm_num) (by norm_num) hβpos, Real.rpow_natCast]
        rw [h1', h2', h3']
        push_cast; ring
      rw [hl]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have h3' : (depthExp d : ℝ) * Real.logb 2 (β : ℝ) ≤ (1 / 4 : ℝ) * M_log :=
        le_trans hEd_logβ (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num))
      linarith
    have hr : (N : ℝ) * ((M₀ * C : ℕ) : ℝ) ^ d * (1 + δ * (2 : ℝ) ^ w N / (N : ℝ)) *
        (β : ℝ) ^ depthExp d =
        (((M₀ * C : ℕ) : ℝ) ^ d * (β : ℝ) ^ depthExp d) *
          ((N : ℝ) * (1 + δ * (2 : ℝ) ^ w N / (N : ℝ))) := by ring
    rw [hr]
    calc (((M₀ * C : ℕ) : ℝ) ^ d * (β : ℝ) ^ depthExp d) *
          ((N : ℝ) * (1 + δ * (2 : ℝ) ^ w N / (N : ℝ)))
        ≤ (2 : ℝ) ^ ((5 / 8 : ℝ) * M_log) * (2 * (2 : ℝ) ^ ((w N : ℝ) - M_log)) :=
          mul_le_mul hMC_pow hΛN_le (by positivity) (by positivity)
      _ = (2 : ℝ) ^ ((w N : ℝ) + (1 - (3 / 8 : ℝ) * M_log)) := by
          have h2eq : (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
          conv_lhs =>
            rw [show (2 : ℝ) ^ ((5 / 8 : ℝ) * M_log) * (2 * (2 : ℝ) ^ ((w N : ℝ) - M_log)) =
              (2 : ℝ) ^ ((5 / 8 : ℝ) * M_log) * (2 : ℝ) ^ (1 : ℝ) *
                (2 : ℝ) ^ ((w N : ℝ) - M_log) by rw [← h2eq]; ring]
            rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
          congr 1; ring
      _ ≤ (2 : ℝ) ^ (w N : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = (2 : ℝ) ^ w N := Real.rpow_natCast _ _
  -- Invoke Theorem 5(a) on embedded `M₀`-ensemble
  let D' : Fin M₀ → MembershipStructure (w N) (C * N) :=
    fun i => embedStructure hS (D (Fin.castLE hM₀_le i))
  let M' : Fin M₀ → Mem (w N) (C * N) :=
    fun i => padMem_embed hS (M_init (Fin.castLE hM₀_le i))
  obtain ⟨ks, hnd, hlen, hBad⟩ :=
    thm5a_ensemble_cell_changes N (w N) C M₀ d β δ hN hw_ceil hC hM₀_pos hd hδ
      hβ1 hβw hβK hβN hβU D' M'
  obtain ⟨i, hiGood⟩ := exists_good_in_prefix hγ0 hγ1 (hFail ks hnd hlen)
  have hfl_le : Nat.floor (T * (N : ℝ)) ≤ (β / (1000000 * 21 ^ d * M₀)) * N := by
    have h1' : T * (N : ℝ) ≤ ((Nat.ceil T * N : ℕ) : ℝ) := by
      push_cast; exact mul_le_mul_of_nonneg_right (Nat.le_ceil T) hNpos.le
    exact le_trans (Nat.floor_le_of_le h1') (Nat.mul_le_mul_right N hTceil_le_Tseed)
  have hiGood' : IsGoodOnInserts (D' i) (M' i) d δ ((β / (1000000 * 21 ^ d * M₀)) * N) ks := by
    rw [isGoodOnInserts_embed]
    exact ⟨hiGood.1, le_trans hiGood.2 hfl_le⟩
  exact hBad i hiGood'

/-! ## 5. Multi-Copy Clean-and-Kill Loop & Theorem 5(d) -/

/-- `D` starting from arbitrary initial memory `M_init` executes `seq` correctly on every
executed lookup within symmetric amortized probe cost `t`. -/
def CorrectlyExecutesFromWithinAmortized {w S : ℕ} (D : MembershipStructure w S)
    (M_init : Mem w S) (seq : List (Op w)) (t : ℝ) : Prop :=
  let res := execSeqFrom D M_init ∅ seq
  res.2.2.1 = true ∧ (res.2.2.2 : ℝ) ≤ t * (seq.length : ℝ)

/-- `D` starting from arbitrary initial memory `M_init` maintains `δ`-AMQ validity at every step
of `seq` within symmetric amortized probe cost `t`. -/
def CorrectlyExecutesDeltaAMQFromWithinAmortized {w S : ℕ} (D : MembershipStructure w S)
    (M_init : Mem w S) (δ : ℝ) (seq : List (Op w)) (t : ℝ) : Prop :=
  let res := execSeqFrom D M_init ∅ seq
  allStepsDeltaValidFrom D δ M_init ∅ seq ∧ (res.2.2.2 : ℝ) ≤ t * (seq.length : ℝ)

private lemma correctlyExecutesFromWithinAmortized_embed {w S S' : ℕ} (hS : S ≤ S')
    (D : MembershipStructure w S) (M_init : Mem w S) (seq : List (Op w)) (t : ℝ) :
    CorrectlyExecutesFromWithinAmortized (embedStructure hS D) (padMem_embed hS M_init) seq t ↔
      CorrectlyExecutesFromWithinAmortized D M_init seq t := by
  unfold CorrectlyExecutesFromWithinAmortized
  dsimp only
  have h := execSeqFrom_embedStructure hS D (padMem_embed hS M_init) ∅ seq
  rw [restrictMem_padMem_embed] at h
  rw [h.2]

private lemma allStepsDeltaValidFrom_prefix {w S : ℕ} (D : MembershipStructure w S) (δ : ℝ)
    (M : Mem w S) (X : Finset (Fin (2 ^ w))) (s₁ s₂ : List (Op w))
    (h : allStepsDeltaValidFrom D δ M X (s₁ ++ s₂)) :
    allStepsDeltaValidFrom D δ M X s₁ := by
  induction s₁ generalizing M X with
  | nil => exact allStepsDeltaValidFrom_head h
  | cons σ rest ih =>
      simp only [List.cons_append, allStepsDeltaValidFrom] at h ⊢
      exact ⟨h.1, ih _ _ h.2⟩

private lemma isValidSeqFrom_replicate_lookup {w : ℕ} (N : ℕ) (X : Finset (Fin (2 ^ w)))
    (hX : X.card ≤ N) (x : Fin (2 ^ w)) (k : ℕ) :
    IsValidSeqFrom N X (List.replicate k (.lookup x)) := by
  induction k with
  | zero => simp [IsValidSeqFrom]
  | succ k ih => exact ⟨hX, ih⟩

private lemma isDeleteFreeDistinctFrom_replicate_lookup {w : ℕ} (X : Finset (Fin (2 ^ w)))
    (x : Fin (2 ^ w)) (k : ℕ) :
    IsDeleteFreeDistinctFrom X (List.replicate k (.lookup x)) := by
  induction k with
  | zero => simp [IsDeleteFreeDistinctFrom]
  | succ k ih => exact ih

/-- Shared multi-copy state for the Clean-and-Kill reduction (Theorem 5(d)). -/
private structure MultiState (w S K : ℕ) where
  mems : Fin K → Mem w S
  probes : Fin K → ℕ
  alive : Fin K → Bool
  trace : List (Op w)
  setState : Finset (Fin (2 ^ w))

private def multiPot {w S K : ℕ} (P_max d : ℕ) (st : MultiState w S K) : ℕ :=
  ∑ i : Fin K, if st.alive i then st.probes i / (d + 1) else P_max / (d + 1) + 1

private lemma multiPot_le {w S K : ℕ} (P_max d : ℕ) (st : MultiState w S K)
    (hp : ∀ i, st.probes i ≤ P_max) :
    multiPot P_max d st ≤ K * (P_max / (d + 1) + 1) := by
  have hterm : ∀ i : Fin K,
      (if st.alive i then st.probes i / (d + 1) else P_max / (d + 1) + 1) ≤
        P_max / (d + 1) + 1 := by
    intro i
    split_ifs
    · have := Nat.div_le_div_right (hp i) (c := d + 1); omega
    · exact le_rfl
  calc multiPot P_max d st
      ≤ ∑ _i : Fin K, (P_max / (d + 1) + 1) := Finset.sum_le_sum fun i _ => hterm i
    _ = K * (P_max / (d + 1) + 1) := by simp

/-- Single-operation transition across all `K` copies, freezing any copy that violates `stepOk`
or would exceed `P_max` cumulative probes. -/
private noncomputable def multiApplyOp {w S K : ℕ}
    (D : Fin K → MembershipStructure w S) (P_max : ℕ)
    (stepOk : Fin K → Op w → Mem w S → Bool → Finset (Fin (2 ^ w)) → Finset (Fin (2 ^ w)) → Prop)
    (st : MultiState w S K) (σ : Op w) : MultiState w S K :=
  let X' := applyOp st.setState σ
  { mems := fun i =>
      if st.alive i then
        let r := execTree (st.mems i) ((D i).tree σ)
        if st.probes i + r.2.2 ≤ P_max ∧ stepOk i σ r.1 r.2.1 st.setState X' then r.1 else st.mems i
      else st.mems i
    probes := fun i =>
      if st.alive i then
        let r := execTree (st.mems i) ((D i).tree σ)
        if st.probes i + r.2.2 ≤ P_max ∧ stepOk i σ r.1 r.2.1 st.setState X' then
          st.probes i + r.2.2
        else st.probes i
      else st.probes i
    alive := fun i =>
      if st.alive i then
        let r := execTree (st.mems i) ((D i).tree σ)
        decide (st.probes i + r.2.2 ≤ P_max ∧ stepOk i σ r.1 r.2.1 st.setState X')
      else false
    trace := st.trace ++ [σ]
    setState := X' }

private lemma multiApplyOp_props {w S K : ℕ}
    (D : Fin K → MembershipStructure w S) (P_max d : ℕ)
    (stepOk : Fin K → Op w → Mem w S → Bool → Finset (Fin (2 ^ w)) → Finset (Fin (2 ^ w)) → Prop)
    (st : MultiState w S K) (σ : Op w) (hp : ∀ i, st.probes i ≤ P_max) :
    let st' := multiApplyOp D P_max stepOk st σ
    (∀ i, st'.probes i ≤ P_max) ∧
    (∀ i, st.probes i ≤ st'.probes i) ∧
    (∀ i, hammingDist (st.mems i) (st'.mems i) ≤ st'.probes i - st.probes i) ∧
    multiPot P_max d st ≤ multiPot P_max d st' := by
  have hper : ∀ i : Fin K,
      let st' := multiApplyOp D P_max stepOk st σ
      st'.probes i ≤ P_max ∧
      st.probes i ≤ st'.probes i ∧
      hammingDist (st.mems i) (st'.mems i) ≤ st'.probes i - st.probes i ∧
      (if st.alive i then st.probes i / (d + 1) else P_max / (d + 1) + 1) ≤
        (if st'.alive i then st'.probes i / (d + 1) else P_max / (d + 1) + 1) := by
    intro i
    dsimp only [multiApplyOp]
    by_cases ha : st.alive i = true
    · simp only [ha, ↓reduceIte]
      by_cases hok : st.probes i + (execTree (st.mems i) ((D i).tree σ)).2.2 ≤ P_max ∧
          stepOk i σ (execTree (st.mems i) ((D i).tree σ)).1
            (execTree (st.mems i) ((D i).tree σ)).2.1 st.setState (applyOp st.setState σ)
      · simp only [hok, and_self, decide_true, ↓reduceIte]
        refine ⟨trivial, Nat.le_add_right _ _, ?_, ?_⟩
        · rw [Nat.add_sub_cancel_left]
          exact hammingDist_execTree_le_probes (st.mems i) ((D i).tree σ)
        · exact Nat.div_le_div_right (Nat.le_add_right _ _)
      · simp only [hok, decide_false, Bool.false_eq_true, ↓reduceIte]
        have hdiv := Nat.div_le_div_right (hp i) (c := d + 1)
        exact ⟨hp i, le_rfl, by simp [hammingDist_self], by omega⟩
    · simp only [ha, ↓reduceIte, Bool.false_eq_true, hp i, le_rfl, hammingDist_self, Nat.zero_le,
        and_self]
  exact ⟨fun i => (hper i).1, fun i => (hper i).2.1, fun i => (hper i).2.2.1,
    Finset.sum_le_sum fun i _ => (hper i).2.2.2⟩

private lemma multiApplyOp_pot_strict {w S K : ℕ}
    (D : Fin K → MembershipStructure w S) (P_max d : ℕ)
    (stepOk : Fin K → Op w → Mem w S → Bool → Finset (Fin (2 ^ w)) → Finset (Fin (2 ^ w)) → Prop)
    (st : MultiState w S K) (i₀ : Fin K) (x : Fin (2 ^ w))
    (hp : ∀ i, st.probes i ≤ P_max)
    (ha₀ : st.alive i₀ = true)
    (htrig : d < (execTree (st.mems i₀) ((D i₀).tree (.lookup x))).2.2 ∨
      ¬ stepOk i₀ (.lookup x) (execTree (st.mems i₀) ((D i₀).tree (.lookup x))).1
          (execTree (st.mems i₀) ((D i₀).tree (.lookup x))).2.1 st.setState st.setState) :
    multiPot P_max d st + 1 ≤ multiPot P_max d (multiApplyOp D P_max stepOk st (.lookup x)) := by
  let st' := multiApplyOp D P_max stepOk st (.lookup x)
  let f : Fin K → ℕ := fun i => if st.alive i then st.probes i / (d + 1) else P_max / (d + 1) + 1
  let g : Fin K → ℕ := fun i => if st'.alive i then st'.probes i / (d + 1) else P_max / (d + 1) + 1
  have hle : ∀ i : Fin K, f i ≤ g i := by
    intro i
    dsimp only [f, g, st', multiApplyOp]
    by_cases ha : st.alive i = true
    · simp only [ha, ↓reduceIte]
      by_cases hok : st.probes i + (execTree (st.mems i) ((D i).tree (.lookup x))).2.2 ≤ P_max ∧
          stepOk i (.lookup x) (execTree (st.mems i) ((D i).tree (.lookup x))).1
            (execTree (st.mems i) ((D i).tree (.lookup x))).2.1 st.setState (applyOp st.setState (.lookup x))
      · simp only [hok, and_self, decide_true, ↓reduceIte]
        exact Nat.div_le_div_right (Nat.le_add_right _ _)
      · simp only [hok, decide_false, Bool.false_eq_true, ↓reduceIte]
        have := Nat.div_le_div_right (hp i) (c := d + 1)
        omega
    · simp only [ha, Bool.false_eq_true, ↓reduceIte, le_rfl]
  have hstrict : f i₀ + 1 ≤ g i₀ := by
    dsimp only [f, g, st', multiApplyOp]
    simp only [ha₀, ↓reduceIte]
    by_cases hok : st.probes i₀ + (execTree (st.mems i₀) ((D i₀).tree (.lookup x))).2.2 ≤ P_max ∧
        stepOk i₀ (.lookup x) (execTree (st.mems i₀) ((D i₀).tree (.lookup x))).1
          (execTree (st.mems i₀) ((D i₀).tree (.lookup x))).2.1 st.setState (applyOp st.setState (.lookup x))
    · simp only [hok, and_self, decide_true, ↓reduceIte]
      have hgt : d + 1 ≤ (execTree (st.mems i₀) ((D i₀).tree (.lookup x))).2.2 := by
        rcases htrig with h1 | h2
        · omega
        · exact absurd hok.2 h2
      have hdiv_ge : (st.probes i₀ + (d + 1)) / (d + 1) ≤
          (st.probes i₀ + (execTree (st.mems i₀) ((D i₀).tree (.lookup x))).2.2) / (d + 1) :=
        Nat.div_le_div_right (by omega)
      rw [Nat.add_div_right _ (Nat.succ_pos d)] at hdiv_ge
      exact hdiv_ge
    · simp only [hok, decide_false, Bool.false_eq_true, ↓reduceIte]
      have := Nat.div_le_div_right (hp i₀) (c := d + 1)
      omega
  have hsum : (∑ i ∈ Finset.univ.erase i₀, f i) ≤ ∑ i ∈ Finset.univ.erase i₀, g i :=
    Finset.sum_le_sum fun i _ => hle i
  have hf_eq : multiPot P_max d st = f i₀ + ∑ i ∈ Finset.univ.erase i₀, f i :=
    (Finset.add_sum_erase Finset.univ f (Finset.mem_univ i₀)).symm
  have hg_eq : multiPot P_max d st' = g i₀ + ∑ i ∈ Finset.univ.erase i₀, g i :=
    (Finset.add_sum_erase Finset.univ g (Finset.mem_univ i₀)).symm
  change multiPot P_max d st + 1 ≤ multiPot P_max d st'
  omega

/-- Fuel-bounded multi-copy Clean-and-Kill loop. -/
private noncomputable def multiCleanKill {w S K : ℕ}
    (D : Fin K → MembershipStructure w S) (P_max : ℕ)
    (stepOk : Fin K → Op w → Mem w S → Bool → Finset (Fin (2 ^ w)) → Finset (Fin (2 ^ w)) → Prop)
    (dirty : Fin K → Mem w S → Finset (Fin (2 ^ w)) → Fin (2 ^ w) → Prop) :
    ℕ → MultiState w S K → MultiState w S K
  | 0, st => st
  | fuel + 1, st =>
      if h : ∃ p : Fin K × Fin (2 ^ w), st.alive p.1 = true ∧ dirty p.1 (st.mems p.1) st.setState p.2 then
        let p := Classical.choose h
        multiCleanKill D P_max stepOk dirty fuel (multiApplyOp D P_max stepOk st (.lookup p.2))
      else st

private lemma multiCleanKill_spec {w S K : ℕ}
    (D : Fin K → MembershipStructure w S) (P_max d : ℕ)
    (stepOk : Fin K → Op w → Mem w S → Bool → Finset (Fin (2 ^ w)) → Finset (Fin (2 ^ w)) → Prop)
    (dirty : Fin K → Mem w S → Finset (Fin (2 ^ w)) → Fin (2 ^ w) → Prop)
    (hdirty_trig : ∀ i M X x, dirty i M X x →
      d < (execTree M ((D i).tree (.lookup x))).2.2 ∨
      ¬ stepOk i (.lookup x) (execTree M ((D i).tree (.lookup x))).1
          (execTree M ((D i).tree (.lookup x))).2.1 X X)
    (fuel : ℕ) (st : MultiState w S K)
    (hp : ∀ i, st.probes i ≤ P_max)
    (hfuel : K * (P_max / (d + 1) + 1) ≤ multiPot P_max d st + fuel) :
    let st' := multiCleanKill D P_max stepOk dirty fuel st
    (∀ i, st'.probes i ≤ P_max) ∧
    (∀ i, st.probes i ≤ st'.probes i) ∧
    (∀ i, hammingDist (st.mems i) (st'.mems i) ≤ st'.probes i - st.probes i) ∧
    multiPot P_max d st ≤ multiPot P_max d st' ∧
    st'.setState = st.setState ∧
    (∃ extra : List (Op w), IsOnlyLookups extra ∧ st'.trace = st.trace ++ extra ∧
      extra.length ≤ multiPot P_max d st' - multiPot P_max d st) ∧
    (∀ i x, st'.alive i = true → ¬ dirty i (st'.mems i) st'.setState x) := by
  induction fuel generalizing st with
  | zero =>
      dsimp only [multiCleanKill]
      refine ⟨hp, fun _ => le_rfl, fun _ => by simp [hammingDist_self], le_rfl, rfl,
        ⟨[], trivial, by simp, by simp⟩, ?_⟩
      intro i x ha hd_dirty
      have hinc := multiApplyOp_pot_strict D P_max d stepOk st i x hp ha
        (hdirty_trig i (st.mems i) st.setState x hd_dirty)
      have hpr := (multiApplyOp_props D P_max d stepOk st (.lookup x) hp).1
      have hub := multiPot_le P_max d (multiApplyOp D P_max stepOk st (.lookup x)) hpr
      omega
  | succ fuel ih =>
      dsimp only [multiCleanKill]
      split_ifs with h
      · let p := Classical.choose h
        have hp_spec : st.alive p.1 = true ∧ dirty p.1 (st.mems p.1) st.setState p.2 :=
          Classical.choose_spec h
        let st1 := multiApplyOp D P_max stepOk st (.lookup p.2)
        have h1 := multiApplyOp_props D P_max d stepOk st (.lookup p.2) hp
        have hinc : multiPot P_max d st + 1 ≤ multiPot P_max d st1 :=
          multiApplyOp_pot_strict D P_max d stepOk st p.1 p.2 hp hp_spec.1
            (hdirty_trig p.1 (st.mems p.1) st.setState p.2 hp_spec.2)
        have hfuel1 : K * (P_max / (d + 1) + 1) ≤ multiPot P_max d st1 + fuel := by omega
        obtain ⟨hp2, hle2, hdist2, hpot2, hset2, ⟨extra2, hlook2, htr2, hlen2⟩, hclean2⟩ :=
          ih st1 h1.1 hfuel1
        refine ⟨hp2, fun i => le_trans (h1.2.1 i) (hle2 i), fun i => ?_,
          le_trans h1.2.2.2 hpot2, ?_, ?_, hclean2⟩
        · have htri := hammingDist_triangle (st.mems i) (st1.mems i)
            ((multiCleanKill D P_max stepOk dirty fuel st1).mems i)
          have hd1 : hammingDist (st.mems i) (st1.mems i) ≤ st1.probes i - st.probes i := h1.2.2.1 i
          have hd2 := hdist2 i
          have hl1 : st.probes i ≤ st1.probes i := h1.2.1 i
          have hl2 := hle2 i
          change hammingDist (st.mems i) ((multiCleanKill D P_max stepOk dirty fuel st1).mems i) ≤
            (multiCleanKill D P_max stepOk dirty fuel st1).probes i - st.probes i
          omega
        · simpa [st1, multiApplyOp, applyOp] using hset2
        · refine ⟨.lookup p.2 :: extra2, hlook2, ?_, ?_⟩
          · rw [htr2]; simp [st1, multiApplyOp]
          · change extra2.length + 1 ≤ multiPot P_max d (multiCleanKill D P_max stepOk dirty fuel st1) - multiPot P_max d st
            omega
      · push Not at h
        refine ⟨hp, fun _ => le_rfl, fun _ => by simp [hammingDist_self], le_rfl, rfl,
          ⟨[], trivial, by simp, by simp⟩, fun i x ha => h (i, x) ha⟩

/-- Synchronized invariant: if copy `i` is alive in `st`, its memory and probe count match the
exact sequential execution of `D i` from `M_init i` along `st.trace`, and `st.setState` matches
the set state along `st.trace`. -/
private def MultiSynced {w S K : ℕ} (D : Fin K → MembershipStructure w S)
    (M_init : Fin K → Mem w S) (st : MultiState w S K) : Prop :=
  (∀ i : Fin K, st.setState = (execSeqFrom (D i) (M_init i) ∅ st.trace).2.1) ∧
  (∀ i : Fin K, st.alive i = true →
    st.mems i = (execSeqFrom (D i) (M_init i) ∅ st.trace).1 ∧
    st.probes i = (execSeqFrom (D i) (M_init i) ∅ st.trace).2.2.2)

private lemma multiApplyOp_synced {w S K : ℕ}
    (D : Fin K → MembershipStructure w S) (M_init : Fin K → Mem w S) (P_max : ℕ)
    (stepOk : Fin K → Op w → Mem w S → Bool → Finset (Fin (2 ^ w)) → Finset (Fin (2 ^ w)) → Prop)
    (st : MultiState w S K) (σ : Op w) (hs : MultiSynced D M_init st) :
    MultiSynced D M_init (multiApplyOp D P_max stepOk st σ) := by
  refine ⟨fun i => ?_, fun i ha' => ?_⟩
  · dsimp only [multiApplyOp]
    rw [execSeqFrom_append]
    dsimp only
    rw [← hs.1 i]
    simp [execSeqFrom]
  · dsimp only [multiApplyOp] at ha' ⊢
    by_cases ha : st.alive i = true
    · simp only [ha, ↓reduceIte] at ha' ⊢
      have hok := of_decide_eq_true ha'
      obtain ⟨hm, hp⟩ := hs.2 i ha
      rw [execSeqFrom_append]
      dsimp only
      rw [← hm, ← hp, ← hs.1 i]
      simp only [hok, execSeqFrom, add_zero]
      exact ⟨rfl, rfl⟩
    · simp only [ha, ↓reduceIte, Bool.false_eq_true] at ha'

private lemma multiCleanKill_synced {w S K : ℕ}
    (D : Fin K → MembershipStructure w S) (M_init : Fin K → Mem w S) (P_max : ℕ)
    (stepOk : Fin K → Op w → Mem w S → Bool → Finset (Fin (2 ^ w)) → Finset (Fin (2 ^ w)) → Prop)
    (dirty : Fin K → Mem w S → Finset (Fin (2 ^ w)) → Fin (2 ^ w) → Prop)
    (fuel : ℕ) (st : MultiState w S K) (hs : MultiSynced D M_init st) :
    MultiSynced D M_init (multiCleanKill D P_max stepOk dirty fuel st) := by
  induction fuel generalizing st with
  | zero => exact hs
  | succ fuel ih =>
      dsimp only [multiCleanKill]
      split_ifs with h
      · exact ih _ (multiApplyOp_synced D M_init P_max stepOk st _ hs)
      · exact hs

/-- Run a sequence of operations `ops` via `multiApplyOp`. -/
private noncomputable def multiApplyList {w S K : ℕ}
    (D : Fin K → MembershipStructure w S) (P_max : ℕ)
    (stepOk : Fin K → Op w → Mem w S → Bool → Finset (Fin (2 ^ w)) → Finset (Fin (2 ^ w)) → Prop)
    (st : MultiState w S K) : List (Op w) → MultiState w S K
  | [] => st
  | σ :: rest => multiApplyList D P_max stepOk (multiApplyOp D P_max stepOk st σ) rest

private lemma multiApplyList_props {w S K : ℕ}
    (D : Fin K → MembershipStructure w S) (P_max d : ℕ)
    (stepOk : Fin K → Op w → Mem w S → Bool → Finset (Fin (2 ^ w)) → Finset (Fin (2 ^ w)) → Prop)
    (st : MultiState w S K) (ops : List (Op w)) (hp : ∀ i, st.probes i ≤ P_max) :
    let st' := multiApplyList D P_max stepOk st ops
    (∀ i, st'.probes i ≤ P_max) ∧
    (∀ i, st.probes i ≤ st'.probes i) ∧
    (∀ i, hammingDist (st.mems i) (st'.mems i) ≤ st'.probes i - st.probes i) ∧
    multiPot P_max d st ≤ multiPot P_max d st' ∧
    st'.trace = st.trace ++ ops ∧
    st'.setState = applyOps st.setState ops := by
  induction ops generalizing st with
  | nil =>
      dsimp only [multiApplyList]
      refine ⟨hp, fun _ => le_rfl, fun _ => by simp [hammingDist_self], le_rfl,
        (List.append_nil st.trace).symm, rfl⟩
  | cons σ rest ih =>
      have h1 := multiApplyOp_props D P_max d stepOk st σ hp
      obtain ⟨hp2, hle2, hd2, hpot2, htr2, hset2⟩ := ih (multiApplyOp D P_max stepOk st σ) h1.1
      refine ⟨hp2, fun i => le_trans (h1.2.1 i) (hle2 i), fun i => ?_,
        le_trans h1.2.2.2 hpot2, ?_, hset2⟩
      · dsimp only [multiApplyList]
        have htri := hammingDist_triangle (st.mems i) ((multiApplyOp D P_max stepOk st σ).mems i)
          ((multiApplyList D P_max stepOk (multiApplyOp D P_max stepOk st σ) rest).mems i)
        have h1d := h1.2.2.1 i; have h2d := hd2 i; have hl1 := h1.2.1 i; have hl2 := hle2 i
        omega
      · dsimp only [multiApplyList]; rw [htr2]; simp [multiApplyOp]

private lemma multiApplyList_synced {w S K : ℕ}
    (D : Fin K → MembershipStructure w S) (M_init : Fin K → Mem w S) (P_max : ℕ)
    (stepOk : Fin K → Op w → Mem w S → Bool → Finset (Fin (2 ^ w)) → Finset (Fin (2 ^ w)) → Prop)
    (st : MultiState w S K) (ops : List (Op w)) (hs : MultiSynced D M_init st) :
    MultiSynced D M_init (multiApplyList D P_max stepOk st ops) := by
  induction ops generalizing st with
  | nil => exact hs
  | cons σ rest ih => exact ih _ (multiApplyOp_synced D M_init P_max stepOk st σ hs)

/-- Batch-history driver: start from cleaned `st0`, and after each batch `b`, apply `b.map Op.insert`
and then run `multiCleanKill`. -/
private noncomputable def multiRunHistory {w S K : ℕ}
    (D : Fin K → MembershipStructure w S) (P_max : ℕ)
    (stepOk : Fin K → Op w → Mem w S → Bool → Finset (Fin (2 ^ w)) → Finset (Fin (2 ^ w)) → Prop)
    (dirty : Fin K → Mem w S → Finset (Fin (2 ^ w)) → Fin (2 ^ w) → Prop)
    (fuel : ℕ) (st : MultiState w S K) : List (Batch w) → MultiState w S K
  | [] => st
  | b :: rest =>
      let st1 := multiApplyList D P_max stepOk st (b.map Op.insert)
      let st2 := multiCleanKill D P_max stepOk dirty fuel st1
      multiRunHistory D P_max stepOk dirty fuel st2 rest

private lemma multiRunHistory_append {w S K : ℕ}
    (D : Fin K → MembershipStructure w S) (P_max : ℕ)
    (stepOk : Fin K → Op w → Mem w S → Bool → Finset (Fin (2 ^ w)) → Finset (Fin (2 ^ w)) → Prop)
    (dirty : Fin K → Mem w S → Finset (Fin (2 ^ w)) → Fin (2 ^ w) → Prop)
    (fuel : ℕ) (st : MultiState w S K) (H₁ H₂ : List (Batch w)) :
    multiRunHistory D P_max stepOk dirty fuel st (H₁ ++ H₂) =
      multiRunHistory D P_max stepOk dirty fuel (multiRunHistory D P_max stepOk dirty fuel st H₁) H₂ := by
  induction H₁ generalizing st with
  | nil => rfl
  | cons b rest ih => exact ih _

private lemma isOnlyLookups_valid {w : ℕ} (N : ℕ) (X : Finset (Fin (2 ^ w)))
    (hX : X.card ≤ N) (extra : List (Op w)) (hlook : IsOnlyLookups extra) :
    IsValidSeqFrom N X extra ∧ IsDeleteFreeDistinctFrom X extra ∧ applyOps X extra = X := by
  induction extra with
  | nil => exact ⟨trivial, trivial, rfl⟩
  | cons σ rest ih =>
      cases σ with
      | lookup x =>
          obtain ⟨hv, hdf, hfl⟩ := ih hlook
          exact ⟨⟨hX, hv⟩, hdf, hfl⟩
      | insert _ => exact False.elim hlook
      | delete _ => exact False.elim hlook

private lemma map_insert_valid {w : ℕ} (N : ℕ) (U X : Finset (Fin (2 ^ w))) (b : Batch w)
    (hb : IsValidBatch U X b) (hcard : (applyBatch X b).card ≤ N) :
    IsValidSeqFrom N X (b.map Op.insert) ∧
    IsDeleteFreeDistinctFrom X (b.map Op.insert) ∧
    applyOps X (b.map Op.insert) = applyBatch X b := by
  have hfold : ∀ (l : List (Fin (2 ^ w))) (Y : Finset (Fin (2 ^ w))),
      applyOps Y (l.map Op.insert) = Y ∪ l.toFinset := by
    intro l
    induction l with
    | nil => intro Y; simp
    | cons x rest ih =>
        intro Y
        simp only [List.map_cons, applyOps_cons, applyOp, ih, List.toFinset_cons]
        ext y; simp
  have haux : ∀ (l : List (Fin (2 ^ w))) (Y : Finset (Fin (2 ^ w))),
      l.Nodup → (∀ x ∈ l, x ∉ Y) → (Y ∪ l.toFinset).card ≤ N →
      IsValidSeqFrom N Y (l.map Op.insert) ∧ IsDeleteFreeDistinctFrom Y (l.map Op.insert) := by
    intro l
    induction l with
    | nil => intro _ _ _ _; exact ⟨trivial, trivial⟩
    | cons x rest ih =>
        intro Y hnd hfr hc
        have hnd' := List.nodup_cons.mp hnd
        have hxY : x ∉ Y := hfr x (by simp)
        have hfr' : ∀ y ∈ rest, y ∉ insert x Y := by
          intro y hy hmem
          rcases Finset.mem_insert.mp hmem with rfl | hyY
          · exact hnd'.1 hy
          · exact hfr y (by simp [hy]) hyY
        have hunion : insert x Y ∪ rest.toFinset = Y ∪ (x :: rest).toFinset := by
          ext y; simp [List.toFinset_cons]
        have hc_step : (insert x Y).card ≤ N := by
          have hsub : insert x Y ⊆ Y ∪ (x :: rest).toFinset := by
            rw [← hunion]; exact Finset.subset_union_left
          exact le_trans (Finset.card_le_card hsub) hc
        obtain ⟨hv, hdf⟩ := ih (insert x Y) hnd'.2 hfr' (by rwa [hunion])
        exact ⟨⟨hc_step, hv⟩, ⟨hxY, hdf⟩⟩
  obtain ⟨hv, hdf⟩ := haux b X hb.2.1 (fun x hx => (hb.2.2 x hx).2) hcard
  exact ⟨hv, hdf, hfold b X⟩

/-- Survival lemma for exact mode: if copy `i` executes `st.trace` correctly within `P_max`
probes (and starts alive), then it stays alive across `multiApplyOp` and `multiCleanKill`
and `multiRunHistory`. -/
private lemma multiApplyOp_alive_exact {w S K : ℕ}
    (D : Fin K → MembershipStructure w S) (M_init : Fin K → Mem w S) (P_max : ℕ)
    (st : MultiState w S K) (σ : Op w) (i : Fin K)
    (hs : MultiSynced D M_init st) (ha : st.alive i = true)
    (hres : (execSeqFrom (D i) (M_init i) ∅ (st.trace ++ [σ])).2.2.1 = true ∧
      (execSeqFrom (D i) (M_init i) ∅ (st.trace ++ [σ])).2.2.2 ≤ P_max) :
    (multiApplyOp D P_max
      (fun _ op _ out X _ => match op with | .lookup x => out = decide (x ∈ X) | _ => True)
      st σ).alive i = true := by
  dsimp only [multiApplyOp]
  simp only [ha, ↓reduceIte]
  apply decide_eq_true
  obtain ⟨hm, hp⟩ := hs.2 i ha
  rw [execSeqFrom_append] at hres
  dsimp only at hres
  have hX := hs.1 i
  rw [← hm, ← hp, ← hX] at hres
  simp only [execSeqFrom, Bool.and_true, add_zero] at hres
  refine ⟨hres.2, ?_⟩
  cases σ with
  | lookup x =>
      have hok : ((execTree (st.mems i) ((D i).tree (.lookup x))).2.1 == decide (x ∈ st.setState)) = true :=
        (Bool.and_eq_true _ _).mp hres.1 |>.2
      exact beq_iff_eq.mp hok
  | insert _ => trivial
  | delete _ => trivial

/-- Survival lemma for `δ`-AMQ mode: if copy `i` maintains `allStepsDeltaValidFrom` on
`st.trace ++ [σ]` within `P_max` probes (and starts alive), then it stays alive across
`multiApplyOp`. -/
private lemma multiApplyOp_alive_amq {w S K : ℕ}
    (D : Fin K → MembershipStructure w S) (M_init : Fin K → Mem w S) (δ : ℝ) (P_max : ℕ)
    (st : MultiState w S K) (σ : Op w) (i : Fin K)
    (hs : MultiSynced D M_init st) (ha : st.alive i = true)
    (hres : allStepsDeltaValidFrom (D i) δ (M_init i) ∅ (st.trace ++ [σ]) ∧
      (execSeqFrom (D i) (M_init i) ∅ (st.trace ++ [σ])).2.2.2 ≤ P_max) :
    (multiApplyOp D P_max
      (fun j _ M' _ _ X' => IsDeltaValid (D j) δ M' X') st σ).alive i = true := by
  dsimp only [multiApplyOp]
  simp only [ha, ↓reduceIte]
  apply decide_eq_true
  obtain ⟨hm, hp⟩ := hs.2 i ha
  have hX : applyOps ∅ st.trace = st.setState := by
    rw [← execSeqFrom_setState (D i) (M_init i) ∅ st.trace, ← hs.1 i]
  have hdv := allStepsDeltaValidFrom_append (D i) δ (M_init i) ∅ st.trace [σ] hres.1
  rw [← hm, hX] at hdv
  simp only [allStepsDeltaValidFrom] at hdv
  have hpr := hres.2
  rw [execSeqFrom_append] at hpr
  dsimp only at hpr
  rw [← hm, ← hp, ← hs.1 i] at hpr
  simp only [execSeqFrom, add_zero] at hpr
  exact ⟨hpr, hdv.2⟩

/-- Unified core for Theorem 5(d)(1) handling both exact membership and `δ`-AMQ. -/
private theorem thm5d_core
    (N w C K d T' β P_max : ℕ) (δ : ℝ)
    (hN : 16 ≤ N)
    (hw : Nat.ceil (Real.logb 2 (N : ℝ)) + 2 ≤ w)
    (hC : 1 ≤ C)
    (hK : 1 ≤ K)
    (_hd : 1 ≤ d)
    (hT' : 1 ≤ T')
    (hδ : 0 ≤ δ)
    (hβ1 : 1000000 ≤ β)
    (hβw : w ≤ β)
    (hβT : 1000000 * 21 ^ d * T' ≤ β)
    (hβN : β ^ depthExp d ≤ N)
    (hβU : (N : ℝ) * ((K * C : ℕ) : ℝ) ^ d * (1 + δ * (2 : ℝ) ^ w / (N : ℝ)) *
      (β : ℝ) ^ depthExp d ≤ (2 : ℝ) ^ w)
    (hPotMax : K * (P_max / (d + 1) + 1) ≤ N - 1)
    (hCostCap : K * P_max ≤ T' * N)
    (h2K : 2 * K ≤ N - 1)
    (D : Fin K → MembershipStructure w (C * N))
    (M_init : Fin K → Mem w (C * N))
    (initOk : Fin K → Prop)
    (stepOk : Fin K → Op w → Mem w (C * N) → Bool → Finset (Fin (2 ^ w)) → Finset (Fin (2 ^ w)) → Prop)
    (dirty : Fin K → Mem w (C * N) → Finset (Fin (2 ^ w)) → Fin (2 ^ w) → Prop)
    (GoodTrace : Fin K → List (Op w) → Prop)
    (hdirty_trig : ∀ i M X x, dirty i M X x →
      d < (execTree M ((D i).tree (.lookup x))).2.2 ∨
      ¬ stepOk i (.lookup x) (execTree M ((D i).tree (.lookup x))).1
          (execTree M ((D i).tree (.lookup x))).2.1 X X)
    (hGood_prefix : ∀ i s₁ s₂, GoodTrace i (s₁ ++ s₂) → GoodTrace i s₁)
    (hGood_init : ∀ i, GoodTrace i [] → initOk i)
    (hGood_step : ∀ i st σ, MultiSynced D M_init st → st.alive i = true →
      GoodTrace i (st.trace ++ [σ]) → (multiApplyOp D P_max stepOk st σ).alive i = true)
    (hGood_clean_valid : ∀ i st, MultiSynced D M_init st → st.alive i = true →
      (∀ x, ¬ dirty i (st.mems i) st.setState x) → GoodTrace i st.trace →
      (∀ x, (execTree (st.mems i) ((D i).tree (.lookup x))).2.2 ≤ d) ∧
        IsDeltaValid (D i) δ (st.mems i) st.setState)
    (hAllGood : ∀ seq : List (Op w),
      IsValidSeq N w seq → IsDeleteFreeDistinct seq → N ≤ seq.length → seq.length ≤ 2 * N →
      ∃ i : Fin K, GoodTrace i seq) :
    False := by
  let stRaw : MultiState w (C * N) K :=
    ⟨M_init, fun _ => 0, fun i => decide (initOk i), [], ∅⟩
  have hRaw_p : ∀ i, stRaw.probes i ≤ P_max := fun _ => Nat.zero_le _
  have hRaw_sync : MultiSynced D M_init stRaw := by
    refine ⟨fun _ => rfl, fun i _ => ⟨rfl, rfl⟩⟩
  have hGood_alive_list : ∀ (ops : List (Op w)) (st : MultiState w (C * N) K) (i : Fin K),
      MultiSynced D M_init st → st.alive i = true →
      GoodTrace i (st.trace ++ ops) →
      (multiApplyList D P_max stepOk st ops).alive i = true := by
    intro ops
    induction ops with
    | nil => intro st i _ ha _; exact ha
    | cons σ rest ih =>
        intro st i hs ha hg
        have hg1 : GoodTrace i (st.trace ++ [σ]) := by
          have : st.trace ++ (σ :: rest) = (st.trace ++ [σ]) ++ rest := by simp
          rw [this] at hg
          exact hGood_prefix i _ _ hg
        have ha1 := hGood_step i st σ hs ha hg1
        have hs1 := multiApplyOp_synced D M_init P_max stepOk st σ hs
        have hg_next : GoodTrace i ((multiApplyOp D P_max stepOk st σ).trace ++ rest) := by
          simpa [multiApplyOp] using hg
        exact ih (multiApplyOp D P_max stepOk st σ) i hs1 ha1 hg_next
  have hGood_alive_clean : ∀ (fuel : ℕ) (st : MultiState w (C * N) K) (i : Fin K),
      MultiSynced D M_init st → st.alive i = true →
      GoodTrace i (multiCleanKill D P_max stepOk dirty fuel st).trace →
      (multiCleanKill D P_max stepOk dirty fuel st).alive i = true := by
    intro fuel
    induction fuel with
    | zero => intro st i _ ha _; exact ha
    | succ fuel ih =>
        intro st i hs ha hg
        dsimp only [multiCleanKill] at hg ⊢
        by_cases h : ∃ p : Fin K × Fin (2 ^ w), st.alive p.1 = true ∧ dirty p.1 (st.mems p.1) st.setState p.2
        · simp only [h, ↓reduceDIte] at hg ⊢
          let p := Classical.choose h
          let st1 := multiApplyOp D P_max stepOk st (.lookup p.2)
          -- Note: `st1.trace` is a prefix of `(multiCleanKill ... fuel st1).trace`
          have hpref : ∃ extra, (multiCleanKill D P_max stepOk dirty fuel st1).trace = st1.trace ++ extra := by
            -- prove trace extension directly without needing `hp`!
            have hex : ∀ (f : ℕ) (s : MultiState w (C * N) K),
                ∃ ex, (multiCleanKill D P_max stepOk dirty f s).trace = s.trace ++ ex := by
              intro f
              induction f with
              | zero => intro s; exact ⟨[], by simp [multiCleanKill]⟩
              | succ f' ihf =>
                  intro s
                  dsimp only [multiCleanKill]
                  split_ifs with hf
                  · obtain ⟨ex, hex'⟩ := ihf (multiApplyOp D P_max stepOk s (.lookup (Classical.choose hf).2))
                    exact ⟨.lookup (Classical.choose hf).2 :: ex, by rw [hex']; simp [multiApplyOp]⟩
                  · exact ⟨[], by simp⟩
            exact hex fuel st1
          obtain ⟨ex, hex⟩ := hpref
          have hg1 : GoodTrace i (st.trace ++ [.lookup p.2]) := by
            have hg' : GoodTrace i (multiCleanKill D P_max stepOk dirty fuel st1).trace := hg
            rw [hex] at hg'
            exact hGood_prefix i st1.trace ex hg'
          have ha1 := hGood_step i st (.lookup p.2) hs ha hg1
          have hs1 := multiApplyOp_synced D M_init P_max stepOk st (.lookup p.2) hs
          exact ih st1 i hs1 ha1 hg
        · simp only [h, ↓reduceDIte]
          exact ha
  let st0 := multiCleanKill D P_max stepOk dirty (N - 1) stRaw
  have hst0_spec := multiCleanKill_spec D P_max d stepOk dirty hdirty_trig (N - 1) stRaw hRaw_p (by omega)
  have hst0_sync : MultiSynced D M_init st0 :=
    multiCleanKill_synced D M_init P_max stepOk dirty (N - 1) stRaw hRaw_sync
  have hst0_valid : IsValidSeqFrom N ∅ st0.trace ∧ IsDeleteFreeDistinctFrom ∅ st0.trace ∧
      st0.trace.length ≤ multiPot P_max d st0 ∧ st0.setState = ∅ := by
    obtain ⟨_, _, _, _, hset0, ⟨extra, hlook, htr, hlen⟩, _⟩ := hst0_spec
    have htr' : st0.trace = extra := by simpa [stRaw] using htr
    obtain ⟨hv, hdf, _⟩ := isOnlyLookups_valid N ∅ (by simp) extra hlook
    refine ⟨htr' ▸ hv, htr' ▸ hdf, ?_, hset0⟩
    have hlen' : extra.length ≤ multiPot P_max d st0 - multiPot P_max d stRaw := hlen
    rw [htr']; omega
  have hst0_alive : ∀ i, GoodTrace i st0.trace → st0.alive i = true := by
    intro i hg
    have hg0 : GoodTrace i [] := by
      have : [] ++ st0.trace = st0.trace := rfl
      exact hGood_prefix i [] st0.trace hg
    have ha0 : stRaw.alive i = true := decide_eq_true (hGood_init i hg0)
    exact hGood_alive_clean (N - 1) stRaw i hRaw_sync ha0 hg
  -- Padding helper: given any valid trace of length `≤ 2 * N - 1`, extract a `GoodTrace` witness
  have hPadGood : ∀ (tr : List (Op w)) (X : Finset (Fin (2 ^ w))),
      IsValidSeqFrom N ∅ tr → IsDeleteFreeDistinctFrom ∅ tr →
      applyOps ∅ tr = X → X.card ≤ N → tr.length ≤ 2 * N - 1 →
      ∃ i : Fin K, GoodTrace i tr := by
    intro tr X hv hdf hfl hXc hlen
    let padLen : ℕ := N - tr.length
    let z0 : Fin (2 ^ w) := ⟨0, Nat.two_pow_pos w⟩
    let seq : List (Op w) := tr ++ List.replicate padLen (.lookup z0)
    have hseq_lo : N ≤ seq.length := by simp [seq, padLen]; omega
    have hseq_hi : seq.length ≤ 2 * N := by simp [seq, padLen]; omega
    have hseq_ne : seq ≠ [] := by
      intro h0
      have := congrArg List.length h0
      rw [List.length_nil] at this; omega
    have hseq_val : IsValidSeq N w seq := by
      refine ⟨hseq_ne, ?_⟩
      rw [isValidSeqFrom_append, hfl]
      exact ⟨hv, isValidSeqFrom_replicate_lookup N X hXc z0 padLen⟩
    have hseq_df : IsDeleteFreeDistinct seq := by
      unfold IsDeleteFreeDistinct
      rw [isDeleteFreeDistinctFrom_append, hfl]
      exact ⟨hdf, isDeleteFreeDistinctFrom_replicate_lookup X z0 padLen⟩
    obtain ⟨i, hi⟩ := hAllGood seq hseq_val hseq_df hseq_lo hseq_hi
    exact ⟨i, hGood_prefix i tr _ hi⟩
  -- Driver for histories `H`
  let runH (H : List (Batch w)) : MultiState w (C * N) K :=
    multiRunHistory D P_max stepOk dirty (N - 1) st0 H
  -- Full inductive invariant on `runH H`
  have hRunInv : ∀ (H : List (Batch w)),
      IsValidBatchSeqFrom Finset.univ ∅ H → totalOps H ≤ N →
      let st := runH H
      (∀ i, st.probes i ≤ P_max) ∧
      MultiSynced D M_init st ∧
      st.setState = seqSetState ∅ H ∧
      IsValidSeqFrom N ∅ st.trace ∧
      IsDeleteFreeDistinctFrom ∅ st.trace ∧
      st.trace.length ≤ totalOps H + multiPot P_max d st ∧
      (∀ i x, st.alive i = true → ¬ dirty i (st.mems i) st.setState x) ∧
      (∀ i, GoodTrace i st.trace → st.alive i = true) := by
    intro H
    induction H using List.reverseRecOn with
    | nil =>
        intro _ _
        refine ⟨hst0_spec.1, hst0_sync, by simpa [runH, multiRunHistory, seqSetState] using hst0_valid.2.2.2,
          hst0_valid.1, hst0_valid.2.1, by simpa [runH, multiRunHistory, totalOps] using hst0_valid.2.2.1,
          hst0_spec.2.2.2.2.2.2, hst0_alive⟩
    | append_singleton H b ih =>
        intro hVal hTot
        have hVal_pref : IsValidBatchSeqFrom Finset.univ ∅ H := by
          have := isValidBatchSeqFrom_take' Finset.univ ∅ (H ++ [b]) hVal H.length
          rwa [List.take_left] at this
        have hTot_split : totalOps (H ++ [b]) = totalOps H + b.length := by simp [totalOps]
        obtain ⟨hpH, hsyncH, hsetH, hvH, hdfH, hlenH, hcleanH, haliveH⟩ := ih hVal_pref (by omega)
        -- Extract validity of batch `b` from `seqSetState ∅ H`
        have hb_val : IsValidBatch Finset.univ (seqSetState ∅ H) b := by
          have haux : ∀ (H' : List (Batch w)) (X : Finset (Fin (2 ^ w))),
              IsValidBatchSeqFrom Finset.univ X (H' ++ [b]) →
              IsValidBatch Finset.univ (seqSetState X H') b := by
            intro H'
            induction H' with
            | nil => intro X h; exact h.1
            | cons b' rest ihr => intro X h; exact ihr (applyBatch X b') h.2
          exact haux H ∅ hVal
        have hcard_b : (applyBatch (seqSetState ∅ H) b).card ≤ N := by
          obtain ⟨_, _, hset_all⟩ := flatten_valid_batch_seq Finset.univ ∅ (H ++ [b]) hVal
          have hseq_eq : seqSetState ∅ (H ++ [b]) = applyBatch (seqSetState ∅ H) b := by
            have haux : ∀ (H' : List (Batch w)) (X : Finset (Fin (2 ^ w))),
                seqSetState X (H' ++ [b]) = applyBatch (seqSetState X H') b := by
              intro H'
              induction H' with
              | nil => intro X; rfl
              | cons b' rest ihr => intro X; exact ihr (applyBatch X b')
            exact haux H ∅
          have hflat : (H ++ [b]).flatten.toFinset = applyBatch (seqSetState ∅ H) b := by
            simpa [hseq_eq] using hset_all
          rw [← hflat]
          exact le_trans (List.toFinset_card_le _) (by rw [flatten_len_eq_totalOps]; exact hTot)
        -- Advance by `b.map Op.insert`, then `multiCleanKill`
        let stH := runH H
        let st1 := multiApplyList D P_max stepOk stH (b.map Op.insert)
        let st2 := multiCleanKill D P_max stepOk dirty (N - 1) st1
        have hrun_eq : runH (H ++ [b]) = st2 := by
          dsimp only [runH]
          rw [multiRunHistory_append]
          rfl
        obtain ⟨hp1, hle1, hd1, hpot1, htr1, hset1_eq⟩ :=
          multiApplyList_props D P_max d stepOk stH (b.map Op.insert) hpH
        have hsync1 : MultiSynced D M_init st1 :=
          multiApplyList_synced D M_init P_max stepOk stH (b.map Op.insert) hsyncH
        obtain ⟨hp2, hle2, hd2, hpot2, hset2_eq, ⟨extra, hlook, htr2, hlen_ex⟩, hclean2⟩ :=
          multiCleanKill_spec D P_max d stepOk dirty hdirty_trig (N - 1) st1 hp1 (by omega)
        have hsync2 : MultiSynced D M_init st2 :=
          multiCleanKill_synced D M_init P_max stepOk dirty (N - 1) st1 hsync1
        obtain ⟨hvb, hdf_b, hfl_b⟩ := map_insert_valid N Finset.univ (seqSetState ∅ H) b hb_val hcard_b
        have hflH : applyOps ∅ stH.trace = seqSetState ∅ H := by
          have := execSeqFrom_setState (D ⟨0, by omega⟩) (M_init ⟨0, by omega⟩) ∅ stH.trace
          rw [← this, ← hsyncH.1 ⟨0, by omega⟩, hsetH]
        have hv1 : IsValidSeqFrom N ∅ st1.trace := by
          rw [htr1, isValidSeqFrom_append, hflH]
          exact ⟨hvH, hvb⟩
        have hdf1 : IsDeleteFreeDistinctFrom ∅ st1.trace := by
          rw [htr1, isDeleteFreeDistinctFrom_append, hflH]
          exact ⟨hdfH, hdf_b⟩
        have hset1 : st1.setState = applyBatch (seqSetState ∅ H) b := by
          rw [hset1_eq, hsetH, hfl_b]
        have hfl1 : applyOps ∅ st1.trace = applyBatch (seqSetState ∅ H) b := by
          rw [htr1, applyOps_append, hflH, hfl_b]
        obtain ⟨hv_ex, hdf_ex, _⟩ := isOnlyLookups_valid N (applyBatch (seqSetState ∅ H) b) hcard_b extra hlook
        have hv2 : IsValidSeqFrom N ∅ st2.trace := by
          rw [htr2, isValidSeqFrom_append, hfl1]
          exact ⟨hv1, hv_ex⟩
        have hdf2 : IsDeleteFreeDistinctFrom ∅ st2.trace := by
          rw [htr2, isDeleteFreeDistinctFrom_append, hfl1]
          exact ⟨hdf1, hdf_ex⟩
        have hset2 : st2.setState = seqSetState ∅ (H ++ [b]) := by
          have hseq_eq : seqSetState ∅ (H ++ [b]) = applyBatch (seqSetState ∅ H) b := by
            have haux : ∀ (H' : List (Batch w)) (X : Finset (Fin (2 ^ w))),
                seqSetState X (H' ++ [b]) = applyBatch (seqSetState X H') b := by
              intro H'
              induction H' with
              | nil => intro X; rfl
              | cons b' rest ihr => intro X; exact ihr (applyBatch X b')
            exact haux H ∅
          rw [hset2_eq, hset1, hseq_eq]
        have hlen2 : st2.trace.length ≤ totalOps (H ++ [b]) + multiPot P_max d st2 := by
          rw [htr2, List.length_append, htr1, List.length_append, List.length_map, hTot_split]
          have hlenH' : stH.trace.length ≤ totalOps H + multiPot P_max d stH := hlenH
          have hpot1' : multiPot P_max d stH ≤ multiPot P_max d st1 := hpot1
          have hpot2' : multiPot P_max d st1 ≤ multiPot P_max d st2 := hpot2
          have hlen_ex' : extra.length ≤ multiPot P_max d st2 - multiPot P_max d st1 := hlen_ex
          omega
        have halive2 : ∀ i, GoodTrace i st2.trace → st2.alive i = true := by
          intro i hg2
          have hg1 : GoodTrace i st1.trace := by
            rw [htr2] at hg2; exact hGood_prefix i st1.trace extra hg2
          have hgH : GoodTrace i stH.trace := by
            rw [htr1] at hg1; exact hGood_prefix i stH.trace (b.map Op.insert) hg1
          have haH := haliveH i hgH
          have ha1 : st1.alive i = true :=
            hGood_alive_list (b.map Op.insert) stH i hsyncH haH (by rwa [← htr1])
          exact hGood_alive_clean (N - 1) st1 i hsync1 ha1 hg2
        rw [hrun_eq]
        exact ⟨hp2, hsync2, hset2, hv2, hdf2, hlen2, hclean2, halive2⟩
  -- Initial witness `i₀` for `st0`
  have hPot0_le : multiPot P_max d st0 ≤ N - 1 :=
    le_trans (multiPot_le P_max d st0 hst0_spec.1) hPotMax
  have hInitEx : ∃ i : Fin K, GoodTrace i st0.trace := by
    have hfl0 : applyOps ∅ st0.trace = ∅ := by
      have := execSeqFrom_setState (D ⟨0, by omega⟩) (M_init ⟨0, by omega⟩) ∅ st0.trace
      rw [← this, ← hst0_sync.1 ⟨0, by omega⟩, hst0_valid.2.2.2]
    exact hPadGood st0.trace ∅ hst0_valid.1 hst0_valid.2.1 hfl0 (by simp) (by omega)
  let i₀ : Fin K := Classical.choose hInitEx
  have hi₀_good : GoodTrace i₀ st0.trace := Classical.choose_spec hInitEx
  have hi₀_alive : st0.alive i₀ = true := hst0_alive i₀ hi₀_good
  -- Construct ensemble `CacheStruct` and `OnlinePlayer`
  let stC := mkEnsembleCacheStruct hK d D
  let M_cat_init : Mem w ((K * C) * N) := concatMem st0.mems
  let Λ₀ : ℝ := 1 + δ * (2 : ℝ) ^ w / (N : ℝ)
  have hΛ₀ : (1 : ℝ) ≤ Λ₀ := by
    have : (0 : ℝ) ≤ δ * (2 : ℝ) ^ w / (N : ℝ) := by positivity
    linarith
  let totP (H : List (Batch w)) : ℕ := ∑ i : Fin K, (runH H).probes i
  have hStepProps : ∀ (H : List (Batch w)) (b : Batch w),
      (∀ i, (runH H).probes i ≤ P_max) →
      (∀ i, (runH H).probes i ≤ (runH (H ++ [b])).probes i) ∧
      (∀ i, hammingDist ((runH H).mems i) ((runH (H ++ [b])).mems i) ≤
        (runH (H ++ [b])).probes i - (runH H).probes i) := by
    intro H b hpH
    have hrun_eq : runH (H ++ [b]) =
        multiCleanKill D P_max stepOk dirty (N - 1)
          (multiApplyList D P_max stepOk (runH H) (b.map Op.insert)) := by
      dsimp only [runH]; rw [multiRunHistory_append]; rfl
    rw [hrun_eq]
    have h1 := multiApplyList_props D P_max d stepOk (runH H) (b.map Op.insert) hpH
    have h2 := multiCleanKill_spec D P_max d stepOk dirty hdirty_trig (N - 1)
      (multiApplyList D P_max stepOk (runH H) (b.map Op.insert)) h1.1 (by omega)
    refine ⟨fun i => le_trans (h1.2.1 i) (h2.2.1 i), fun i => ?_⟩
    have htri := hammingDist_triangle ((runH H).mems i)
      ((multiApplyList D P_max stepOk (runH H) (b.map Op.insert)).mems i)
      ((multiCleanKill D P_max stepOk dirty (N - 1)
        (multiApplyList D P_max stepOk (runH H) (b.map Op.insert))).mems i)
    have hd1 := h1.2.2.1 i; have hd2 := h2.2.2.1 i
    have hl1 := h1.2.1 i; have hl2 := h2.2.1 i
    omega
  have hWitness : ∀ (H : List (Batch w)),
      IsValidBatchSeqFrom Finset.univ ∅ H → totalOps H ≤ N →
      ∃ i : Fin K, GoodTrace i (runH H).trace := by
    intro H hH hTot
    obtain ⟨hpH, hsyncH, hsetH, hvH, hdfH, hlenH, _, _⟩ := hRunInv H hH hTot
    have hPot_le : multiPot P_max d (runH H) ≤ N - 1 :=
      le_trans (multiPot_le P_max d (runH H) hpH) hPotMax
    have hfl : applyOps ∅ (runH H).trace = seqSetState ∅ H := by
      have := execSeqFrom_setState (D ⟨0, by omega⟩) (M_init ⟨0, by omega⟩) ∅ (runH H).trace
      rw [← this, ← hsyncH.1 ⟨0, by omega⟩, hsetH]
    have hXc : (seqSetState ∅ H).card ≤ N := by
      obtain ⟨_, _, hset_all⟩ := flatten_valid_batch_seq Finset.univ ∅ H hH
      have hflat : H.flatten.toFinset = seqSetState ∅ H := by simpa using hset_all
      rw [← hflat]
      exact le_trans (List.toFinset_card_le _) (by rw [flatten_len_eq_totalOps]; exact hTot)
    exact hPadGood (runH H).trace (seqSetState ∅ H) hvH hdfH hfl hXc (by omega)
  let pickCache (H : List (Batch w)) : Fin K :=
    if h : IsValidBatchSeqFrom Finset.univ ∅ H ∧ totalOps H ≤ N then
      Classical.choose (hWitness H h.1 h.2)
    else i₀
  let P : OnlinePlayer stC ∅ N M_cat_init i₀ := {
    step := fun H =>
      let prev := H.take (H.length - 1)
      (concatMem (runH H).mems, pickCache H, totP H - totP prev)
    hStepDist := by
      intro H hH j hj1 hjlen
      have hlen_j : (H.take j).length = j := List.length_take_of_le hjlen
      have hprev_eq : (H.take j).take ((H.take j).length - 1) = H.take (j - 1) := by
        rw [hlen_j, List.take_take, Nat.min_eq_left (by omega)]
      have hsplit : H.take j = H.take (j - 1) ++ [H[j - 1]'(by omega)] := by
        have := List.take_succ_eq_append_getElem (l := H) (i := j - 1) (by omega)
        rwa [Nat.sub_add_cancel hj1] at this
      have hval_prev : IsValidBatchSeqFrom Finset.univ ∅ (H.take (j - 1)) :=
        isValidBatchSeqFrom_take' Finset.univ ∅ H hH.2.2 (j - 1)
      have htot_prev : totalOps (H.take (j - 1)) ≤ N := by
        have hsp : H = H.take (j - 1) ++ H.drop (j - 1) := (List.take_append_drop _ _).symm
        have htot : totalOps H = totalOps (H.take (j - 1)) + totalOps (H.drop (j - 1)) := by
          conv_lhs => rw [hsp]
          simp [totalOps]
        have hHN := hH.2.1
        omega
      have hp_prev := (hRunInv (H.take (j - 1)) hval_prev htot_prev).1
      obtain ⟨hmono, hdist⟩ := hStepProps (H.take (j - 1)) (H[j - 1]'(by omega)) hp_prev
      have hmem_prev :
          (if j = 1 then M_cat_init else concatMem (runH (H.take (j - 1))).mems) =
            concatMem (runH (H.take (j - 1))).mems := by
        split_ifs with hj
        · subst hj; rfl
        · rfl
      change hammingDist
          (if j = 1 then M_cat_init else concatMem (runH (H.take (j - 1))).mems)
          (concatMem (runH (H.take j)).mems) ≤
        totP (H.take j) - totP ((H.take j).take ((H.take j).length - 1))
      rw [hmem_prev, hprev_eq, hsplit, hammingDist_concatMem]
      have hsum_le :
          ∑ i : Fin K, hammingDist ((runH (H.take (j - 1))).mems i)
              ((runH (H.take (j - 1) ++ [H[j - 1]'(by omega)])).mems i) ≤
            ∑ i : Fin K, ((runH (H.take (j - 1) ++ [H[j - 1]'(by omega)])).probes i -
              (runH (H.take (j - 1))).probes i) :=
        Finset.sum_le_sum fun i _ => hdist i
      have hsum_sub :
          ∑ i : Fin K, ((runH (H.take (j - 1) ++ [H[j - 1]'(by omega)])).probes i -
              (runH (H.take (j - 1))).probes i) =
            (∑ i : Fin K, (runH (H.take (j - 1) ++ [H[j - 1]'(by omega)])).probes i) -
              (∑ i : Fin K, (runH (H.take (j - 1))).probes i) := by
        have hadd :
            (∑ i : Fin K, ((runH (H.take (j - 1) ++ [H[j - 1]'(by omega)])).probes i -
                (runH (H.take (j - 1))).probes i)) +
              (∑ i : Fin K, (runH (H.take (j - 1))).probes i) =
            ∑ i : Fin K, (runH (H.take (j - 1) ++ [H[j - 1]'(by omega)])).probes i := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (hmono i)
        omega
      dsimp only [totP]
      rw [← hsum_sub]
      exact hsum_le
  }
  -- Initial validity of `(M_cat_init, i₀)`
  have hInitValid : stC.IsValidState N Λ₀ ∅ M_cat_init i₀ := by
    obtain ⟨hclean0, hdv0⟩ := hGood_clean_valid i₀ st0 hst0_sync hi₀_alive
      (fun x => hst0_spec.2.2.2.2.2.2 i₀ x hi₀_alive) hi₀_good
    rw [hst0_valid.2.2.2] at hdv0
    have hro := roTree_amq_valid_of_good (by omega : 1 ≤ N)
      (by simp : (∅ : Finset (Fin (2 ^ w))).card ≤ N) hdv0 hclean0
    refine ⟨by intro x hx; simp at hx, ?_⟩
    have heq :
        (stC.active i₀).filter (fun x => (stC.rtree i₀ x).eval M_cat_init = true) =
          Finset.univ.filter (fun x => (extractROTree d ((D i₀).tree (.lookup x))).eval (st0.mems i₀) = true) := by
      ext x
      simp [stC, mkEnsembleCacheStruct, M_cat_init, shiftROTree_eval_concatMem]
    rw [heq]
    exact hro.2
  -- Advice bound `Nat.clog 2 K < w ≤ β ≤ N / β^{dParam d 0 1}`
  have hB_le : ((Nat.clog 2 K : ℕ) : ℝ) ≤ (N : ℝ) / (β : ℝ) ^ dParam d 0 1 := by
    have hβpos : (0 : ℝ) < (β : ℝ) := by exact_mod_cast (show 0 < β by omega)
    rw [le_div_iff₀ (pow_pos hβpos _)]
    have hclog_le_N : Nat.clog 2 K ≤ Nat.clog 2 N := Nat.clog_mono_right 2 (by omega)
    have hclog_le_w : Nat.clog 2 K ≤ w := by
      have hle_pow : N ≤ 2 ^ Nat.ceil (Real.logb 2 (N : ℝ)) := by
        have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
        have h1 : (N : ℝ) = (2 : ℝ) ^ Real.logb 2 (N : ℝ) :=
          (Real.rpow_logb (by norm_num) (by norm_num) hNpos).symm
        have h2 : (N : ℝ) ≤ (2 : ℝ) ^ (Nat.ceil (Real.logb 2 (N : ℝ)) : ℕ) := by
          conv_lhs => rw [h1]
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
        exact_mod_cast h2
      have hclogN : Nat.clog 2 N ≤ Nat.ceil (Real.logb 2 (N : ℝ)) :=
        (Nat.clog_le_iff_le_pow (by norm_num)).mpr hle_pow
      omega
    have hclog_le_β : Nat.clog 2 K ≤ β := le_trans hclog_le_w hβw
    have hde := dParam_add_eight_le_depthExp d
    have hnat : Nat.clog 2 K * β ^ dParam d 0 1 ≤ N :=
      calc Nat.clog 2 K * β ^ dParam d 0 1
          ≤ β * β ^ dParam d 0 1 := Nat.mul_le_mul_right _ hclog_le_β
        _ = β ^ (dParam d 0 1 + 1) := by rw [pow_succ']
        _ ≤ β ^ depthExp d := Nat.pow_le_pow_right (by omega) (by omega)
        _ ≤ N := hβN
    exact_mod_cast hnat
  have hKC : 1 ≤ K * C := Nat.mul_pos (by omega) (by omega)
  have hN_div_β : (N : ℝ) / (β : ℝ) ^ 1 ≤ (N : ℝ) := by
    rw [pow_one]
    exact div_le_self (Nat.cast_nonneg N) (by exact_mod_cast (show 1 ≤ β by omega))
  obtain ⟨H, hHval, _, hWin⟩ :=
    inductive_depth_lower_bound d
      (N := N) (w := w) (C := K * C) (kC := 0) (T' := T')
      (a := 0) (b := 1) (c := 0) (lam := 0) (β := β) (Λ₀ := Λ₀)
      hN hw hKC hT' hβ1 hβw hβT hΛ₀ hβN (by simpa [depthExp] using hβU)
      stC N Λ₀ (by omega) hN_div_β le_rfl (by simp) le_rfl
      hB_le hΛ₀ (by simp) (by simp [Fintype.card_fin])
      ∅ (by simp) M_cat_init i₀ hInitValid P
  rcases hWin with ⟨j, hj1, hjlen, hnv⟩ | hcost_gt
  · apply hnv
    have hne : H.take j ≠ [] := by
      intro h0
      have := congrArg List.length h0
      rw [List.length_take_of_le hjlen, List.length_nil] at this
      omega
    have htake_from : IsValidBatchSeqFrom Finset.univ ∅ (H.take j) :=
      isValidBatchSeqFrom_take' Finset.univ ∅ H hHval.2.2 j
    have htot_j : totalOps (H.take j) ≤ N := by
      have hsp : H = H.take j ++ H.drop j := (List.take_append_drop j H).symm
      have htot : totalOps H = totalOps (H.take j) + totalOps (H.drop j) := by
        conv_lhs => rw [hsp]
        simp [totalOps]
      have hHN := hHval.2.1
      omega
    obtain ⟨_, hsync_j, hset_j, _, _, _, hclean_j, halive_j⟩ := hRunInv (H.take j) htake_from htot_j
    have hmem_eq : P.memOf (H.take j) = concatMem (runH (H.take j)).mems := by
      simp [OnlinePlayer.memOf, hne, P]
    have hcache_eq : P.cacheOf (H.take j) = Classical.choose (hWitness (H.take j) htake_from htot_j) := by
      change (if H.take j = [] then i₀ else pickCache (H.take j)) =
        Classical.choose (hWitness (H.take j) htake_from htot_j)
      have h1 : (if H.take j = [] then i₀ else pickCache (H.take j)) = pickCache (H.take j) := by
        split_ifs with h0
        · exact absurd h0 hne
        · rfl
      rw [h1]
      dsimp only [pickCache]
      split_ifs with h2
      · rfl
      · exact absurd ⟨htake_from, htot_j⟩ h2
    set iStar := Classical.choose (hWitness (H.take j) htake_from htot_j)
    have hiStar_good : GoodTrace iStar (runH (H.take j)).trace :=
      Classical.choose_spec (hWitness (H.take j) htake_from htot_j)
    have hiStar_alive : (runH (H.take j)).alive iStar = true := halive_j iStar hiStar_good
    obtain ⟨hclean_star, hdv_star⟩ := hGood_clean_valid iStar (runH (H.take j)) hsync_j hiStar_alive
      (fun x => hclean_j iStar x hiStar_alive) hiStar_good
    rw [hset_j] at hdv_star
    have hX_card : (seqSetState ∅ (H.take j)).card ≤ N := by
      obtain ⟨_, _, hset_all⟩ := flatten_valid_batch_seq Finset.univ ∅ (H.take j) htake_from
      have hflat : (H.take j).flatten.toFinset = seqSetState ∅ (H.take j) := by simpa using hset_all
      rw [← hflat]
      exact le_trans (List.toFinset_card_le _) (by rw [flatten_len_eq_totalOps]; exact htot_j)
    have hro := roTree_amq_valid_of_good (by omega : 1 ≤ N) hX_card hdv_star hclean_star
    rw [hmem_eq, hcache_eq]
    refine ⟨?_, ?_⟩
    · intro x hx
      have hxX : x ∈ seqSetState ∅ (H.take j) := (Finset.mem_inter.mp hx).1
      simp only [stC, mkEnsembleCacheStruct, shiftROTree_eval_concatMem]
      exact hro.1 x hxX
    · have heq :
          (stC.active iStar).filter (fun x =>
              (stC.rtree iStar x).eval (concatMem (runH (H.take j)).mems) = true) =
            Finset.univ.filter (fun x =>
              (extractROTree d ((D iStar).tree (.lookup x))).eval
                ((runH (H.take j)).mems iStar) = true) := by
        ext x
        simp [stC, mkEnsembleCacheStruct, shiftROTree_eval_concatMem]
      rw [heq]
      exact hro.2
  · -- Telescope `P.totalCost H + totP [] = totP H ≤ K * P_max ≤ T' * N`
    have htele : ∀ k : ℕ, k ≤ H.length → P.totalCost (H.take k) + totP [] = totP (H.take k) := by
      intro k hk
      induction k with
      | zero =>
          simp only [List.take_zero]
          change 0 + totP [] = totP []
          omega
      | succ k ih =>
          have htake : H.take (k + 1) = H.take k ++ [H[k]'(by omega)] :=
            List.take_succ_eq_append_getElem (by omega)
          rw [htake]
          have hsnoc := OnlinePlayer.totalCost_snoc P (H.take k) (H[k]'(by omega))
          rw [hsnoc]
          have hprev_eq : (H.take k ++ [H[k]'(by omega)]).take
              ((H.take k ++ [H[k]'(by omega)]).length - 1) = H.take k := by
            rw [List.length_append, List.length_singleton, Nat.add_sub_cancel, List.take_left]
          have hval_k : IsValidBatchSeqFrom Finset.univ ∅ (H.take k) :=
            isValidBatchSeqFrom_take' Finset.univ ∅ H hHval.2.2 k
          have htot_k : totalOps (H.take k) ≤ N := by
            have hsp : H = H.take k ++ H.drop k := (List.take_append_drop k H).symm
            have htot : totalOps H = totalOps (H.take k) + totalOps (H.drop k) := by
              conv_lhs => rw [hsp]
              simp [totalOps]
            have hHN := hHval.2.1
            omega
          have hp_k := (hRunInv (H.take k) hval_k htot_k).1
          have hmono := (hStepProps (H.take k) (H[k]'(by omega)) hp_k).1
          have hsum_mono : totP (H.take k) ≤ totP (H.take k ++ [H[k]'(by omega)]) :=
            Finset.sum_le_sum fun i _ => hmono i
          have ihk := ih (by omega)
          change P.totalCost (H.take k) +
              (totP (H.take k ++ [H[k]'(by omega)]) -
                totP ((H.take k ++ [H[k]'(by omega)]).take
                  ((H.take k ++ [H[k]'(by omega)]).length - 1))) + totP [] =
            totP (H.take k ++ [H[k]'(by omega)])
          rw [hprev_eq]
          omega
    have hcost_le_tot : P.totalCost H ≤ totP H := by
      have h := htele H.length le_rfl
      rw [List.take_length] at h
      omega
    have hpH := (hRunInv H hHval.2.2 hHval.2.1).1
    have htot_le : totP H ≤ T' * N := by
      have hsum : totP H ≤ ∑ _i : Fin K, P_max := Finset.sum_le_sum fun i _ => hpH i
      have hKP : (∑ _i : Fin K, P_max) = K * P_max := by simp
      omega
    omega

/-- **Theorem 5(d)(1) (Exact Membership — General `K`-Ensemble Amortized Lower Bound):**
Matches `PROOF.md` Theorem 5(d)(1): without any worst-case lookup assumption, any `K`-ensemble
of space `S = C * N` cells (`2 K ≤ N - 1`, arbitrary `M_init` per member) fails on some
delete-free distinct sequence `seq` of length `m ∈ [N, 2N]` (every member either errs on an
executed lookup in `seq` or makes strictly more than `t * m` probes). -/
theorem thm5d_ensemble_amortized_exact
    (N w C K β : ℕ) (t : ℝ)
    (hN : 16 ≤ N)
    (hw : Nat.ceil (Real.logb 2 (N : ℝ)) + 2 ≤ w)
    (hC : 1 ≤ C)
    (hK : 1 ≤ K)
    (h2K : 2 * K ≤ N - 1)
    (ht : 0 ≤ t)
    (hβ1 : 1000000 ≤ β)
    (hβw : w ≤ β)
    (hβT : 1000000 * 21 ^ (Nat.floor (4 * (K : ℝ) * t) + 1) *
      max 1 (Nat.ceil (2 * (K : ℝ) * t)) ≤ β)
    (hβN : β ^ depthExp (Nat.floor (4 * (K : ℝ) * t) + 1) ≤ N)
    (hβU : (N : ℝ) * ((K * C : ℕ) : ℝ) ^ (Nat.floor (4 * (K : ℝ) * t) + 1) *
      (β : ℝ) ^ depthExp (Nat.floor (4 * (K : ℝ) * t) + 1) ≤ (2 : ℝ) ^ w)
    (D : Fin K → MembershipStructure w (C * N))
    (M_init : Fin K → Mem w (C * N)) :
    ∃ seq : List (Op w),
      IsValidSeq N w seq ∧
      IsDeleteFreeDistinct seq ∧
      N ≤ seq.length ∧ seq.length ≤ 2 * N ∧
      ∀ i : Fin K, ¬ CorrectlyExecutesFromWithinAmortized (D i) (M_init i) seq t := by
  by_contra hAll
  push Not at hAll
  let d : ℕ := Nat.floor (4 * (K : ℝ) * t) + 1
  let T' : ℕ := max 1 (Nat.ceil (2 * (K : ℝ) * t))
  let P_max : ℕ := Nat.floor (2 * t * (N : ℝ))
  have hd : 1 ≤ d := Nat.succ_le_succ (Nat.zero_le _)
  have hT' : 1 ≤ T' := le_max_left _ _
  have hPotMax : K * (P_max / (d + 1) + 1) ≤ N - 1 := by
    have hdiv : K * (P_max / (d + 1)) ≤ N / 2 := by
      by_cases ht0 : t = 0
      · have hP0 : P_max = 0 := by simp [P_max, ht0]
        rw [hP0]; simp
      · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
        have hd1 : 4 * (K : ℝ) * t < ((d + 1 : ℕ) : ℝ) := by
          have hlt := Nat.lt_floor_add_one (4 * (K : ℝ) * t)
          dsimp [d]; push_cast; linarith
        have hP_le : (P_max : ℝ) ≤ 2 * t * (N : ℝ) := Nat.floor_le (by positivity)
        have hdiv_r : ((K * (P_max / (d + 1)) : ℕ) : ℝ) ≤ (N : ℝ) / 2 := by
          push_cast
          have hq : ((P_max / (d + 1) : ℕ) : ℝ) ≤ (P_max : ℝ) / ((d + 1 : ℕ) : ℝ) := Nat.cast_div_le
          have h1 : (K : ℝ) * ((P_max / (d + 1) : ℕ) : ℝ) ≤
              (K : ℝ) * ((2 * t * (N : ℝ)) / ((d + 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left (le_trans hq (div_le_div_of_nonneg_right hP_le (by positivity)))
              (by positivity)
          have h2 : (K : ℝ) * ((2 * t * (N : ℝ)) / ((d + 1 : ℕ) : ℝ)) ≤ (N : ℝ) / 2 := by
            rw [mul_div_assoc', div_le_iff₀ (by positivity : (0 : ℝ) < ((d + 1 : ℕ) : ℝ))]
            have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
            have hNnn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
            have hm := mul_le_mul_of_nonneg_left hd1.le (by positivity : 0 ≤ (N : ℝ) / 2)
            linarith
          exact le_trans h1 h2
        have h2mul : 2 * (K * (P_max / (d + 1))) ≤ N := by
          have : ((2 * (K * (P_max / (d + 1))) : ℕ) : ℝ) ≤ (N : ℝ) := by
            push_cast at hdiv_r ⊢; linarith
          exact_mod_cast this
        omega
    rw [Nat.mul_add, mul_one]
    omega
  have hCostCap : K * P_max ≤ T' * N := by
    have hP_le : (P_max : ℝ) ≤ 2 * t * (N : ℝ) := Nat.floor_le (by positivity)
    have h1 : ((K * P_max : ℕ) : ℝ) ≤ ((T' * N : ℕ) : ℝ) := by
      push_cast
      have hT'_ge : 2 * (K : ℝ) * t ≤ (T' : ℝ) := by
        have hceil_le : (Nat.ceil (2 * (K : ℝ) * t) : ℝ) ≤ (T' : ℝ) := by
          dsimp only [T']
          exact_mod_cast le_max_right 1 (Nat.ceil (2 * (K : ℝ) * t))
        exact le_trans (Nat.le_ceil _) hceil_le
      have hm1 := mul_le_mul_of_nonneg_left hP_le (by positivity : 0 ≤ (K : ℝ))
      have hm2 := mul_le_mul_of_nonneg_right hT'_ge (Nat.cast_nonneg N)
      linarith
    exact_mod_cast h1
  have hβU' : (N : ℝ) * ((K * C : ℕ) : ℝ) ^ d * (1 + (0 : ℝ) * (2 : ℝ) ^ w / (N : ℝ)) *
      (β : ℝ) ^ depthExp d ≤ (2 : ℝ) ^ w := by simpa using hβU
  exact thm5d_core N w C K d T' β P_max 0 hN hw hC hK hd hT' le_rfl hβ1 hβw hβT hβN hβU'
    hPotMax hCostCap h2K D M_init
    (fun _ => True)
    (fun _ op _ out X _ => match op with | .lookup x => out = decide (x ∈ X) | _ => True)
    (fun i M X x => d < (execTree M ((D i).tree (.lookup x))).2.2 ∨
      (execTree M ((D i).tree (.lookup x))).2.1 ≠ decide (x ∈ X))
    (fun i s => (execSeqFrom (D i) (M_init i) ∅ s).2.2.1 = true ∧
      (execSeqFrom (D i) (M_init i) ∅ s).2.2.2 ≤ P_max)
    (fun i M X x h => h)
    (fun i s₁ s₂ hg => by
      rw [execSeqFrom_append] at hg
      dsimp only at hg
      exact ⟨(Bool.and_eq_true _ _).mp hg.1 |>.1, by omega⟩)
    (fun _ _ => trivial)
    (fun i st σ hs ha hg => multiApplyOp_alive_exact D M_init P_max st σ i hs ha hg)
    (fun i st _ _ hclean _ => by
      have hpr : ∀ x, (execTree (st.mems i) ((D i).tree (.lookup x))).2.2 ≤ d := by
        intro x; have := hclean x; push Not at this; exact this.1
      have hout : ∀ x, (execTree (st.mems i) ((D i).tree (.lookup x))).2.1 = decide (x ∈ st.setState) := by
        intro x; have := hclean x; push Not at this; exact this.2
      refine ⟨hpr, fun x hx => by rw [hout x]; exact decide_eq_true hx, ?_⟩
      have hemp : (Finset.univ.filter fun x : Fin (2 ^ w) =>
          x ∉ st.setState ∧ (execTree (st.mems i) ((D i).tree (.lookup x))).2.1 = true) = ∅ := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
          not_and, hout x]
        intro hnx hdec
        exact hnx (of_decide_eq_true hdec)
      rw [hemp]; simp)
    (fun seq hval hdf hlo hhi => by
      obtain ⟨i, hi⟩ := hAll seq hval hdf hlo hhi
      refine ⟨i, hi.1, ?_⟩
      have hle : ((execSeqFrom (D i) (M_init i) ∅ seq).2.2.2 : ℝ) ≤ 2 * t * (N : ℝ) := by
        have hlen_r : (seq.length : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hhi
        have hm := mul_le_mul_of_nonneg_left hlen_r ht
        linarith [hi.2]
      exact Nat.le_floor hle)

/-- **Theorem 5(d)(1) (`δ`-AMQ — General `K`-Ensemble Amortized Lower Bound):**
Matches the `δ`-AMQ statement in `PROOF.md` Theorem 5(d)(1): every `K`-ensemble of space
`S = C * N` cells (`2 K ≤ N - 1`, arbitrary `M_init` per member) fails on some delete-free
distinct sequence `seq` of length `m ∈ [N, 2N]` (every member either fails `δ`-validity at some
step `t' ∈ {0, ..., m}` of `seq` or makes strictly more than `t * m` probes). -/
theorem thm5d_ensemble_amortized_amq
    (N w C K β : ℕ) (δ t : ℝ)
    (hN : 16 ≤ N)
    (hw : Nat.ceil (Real.logb 2 (N : ℝ)) + 2 ≤ w)
    (hC : 1 ≤ C)
    (hK : 1 ≤ K)
    (h2K : 2 * K ≤ N - 1)
    (hδ : 0 ≤ δ)
    (ht : 0 ≤ t)
    (hβ1 : 1000000 ≤ β)
    (hβw : w ≤ β)
    (hβT : 1000000 * 21 ^ (Nat.floor (4 * (K : ℝ) * t) + 1) *
      max 1 (Nat.ceil (2 * (K : ℝ) * t)) ≤ β)
    (hβN : β ^ depthExp (Nat.floor (4 * (K : ℝ) * t) + 1) ≤ N)
    (hβU : (N : ℝ) * ((K * C : ℕ) : ℝ) ^ (Nat.floor (4 * (K : ℝ) * t) + 1) *
      (1 + δ * (2 : ℝ) ^ w / (N : ℝ)) *
      (β : ℝ) ^ depthExp (Nat.floor (4 * (K : ℝ) * t) + 1) ≤ (2 : ℝ) ^ w)
    (D : Fin K → MembershipStructure w (C * N))
    (M_init : Fin K → Mem w (C * N)) :
    ∃ seq : List (Op w),
      IsValidSeq N w seq ∧
      IsDeleteFreeDistinct seq ∧
      N ≤ seq.length ∧ seq.length ≤ 2 * N ∧
      ∀ i : Fin K, ¬ CorrectlyExecutesDeltaAMQFromWithinAmortized (D i) (M_init i) δ seq t := by
  by_contra hAll
  push Not at hAll
  let d : ℕ := Nat.floor (4 * (K : ℝ) * t) + 1
  let T' : ℕ := max 1 (Nat.ceil (2 * (K : ℝ) * t))
  let P_max : ℕ := Nat.floor (2 * t * (N : ℝ))
  have hd : 1 ≤ d := Nat.succ_le_succ (Nat.zero_le _)
  have hT' : 1 ≤ T' := le_max_left _ _
  have hPotMax : K * (P_max / (d + 1) + 1) ≤ N - 1 := by
    have hdiv : K * (P_max / (d + 1)) ≤ N / 2 := by
      by_cases ht0 : t = 0
      · have hP0 : P_max = 0 := by simp [P_max, ht0]
        rw [hP0]; simp
      · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
        have hd1 : 4 * (K : ℝ) * t < ((d + 1 : ℕ) : ℝ) := by
          have hlt := Nat.lt_floor_add_one (4 * (K : ℝ) * t)
          dsimp [d]; push_cast; linarith
        have hP_le : (P_max : ℝ) ≤ 2 * t * (N : ℝ) := Nat.floor_le (by positivity)
        have hdiv_r : ((K * (P_max / (d + 1)) : ℕ) : ℝ) ≤ (N : ℝ) / 2 := by
          push_cast
          have hq : ((P_max / (d + 1) : ℕ) : ℝ) ≤ (P_max : ℝ) / ((d + 1 : ℕ) : ℝ) := Nat.cast_div_le
          have h1 : (K : ℝ) * ((P_max / (d + 1) : ℕ) : ℝ) ≤
              (K : ℝ) * ((2 * t * (N : ℝ)) / ((d + 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left (le_trans hq (div_le_div_of_nonneg_right hP_le (by positivity)))
              (by positivity)
          have h2 : (K : ℝ) * ((2 * t * (N : ℝ)) / ((d + 1 : ℕ) : ℝ)) ≤ (N : ℝ) / 2 := by
            rw [mul_div_assoc', div_le_iff₀ (by positivity : (0 : ℝ) < ((d + 1 : ℕ) : ℝ))]
            have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
            have hm := mul_le_mul_of_nonneg_left hd1.le (by positivity : 0 ≤ (N : ℝ) / 2)
            linarith
          exact le_trans h1 h2
        have h2mul : 2 * (K * (P_max / (d + 1))) ≤ N := by
          have : ((2 * (K * (P_max / (d + 1))) : ℕ) : ℝ) ≤ (N : ℝ) := by
            push_cast at hdiv_r ⊢; linarith
          exact_mod_cast this
        omega
    rw [Nat.mul_add, mul_one]
    omega
  have hCostCap : K * P_max ≤ T' * N := by
    have hP_le : (P_max : ℝ) ≤ 2 * t * (N : ℝ) := Nat.floor_le (by positivity)
    have h1 : ((K * P_max : ℕ) : ℝ) ≤ ((T' * N : ℕ) : ℝ) := by
      push_cast
      have hT'_ge : 2 * (K : ℝ) * t ≤ (T' : ℝ) := by
        have hceil_le : (Nat.ceil (2 * (K : ℝ) * t) : ℝ) ≤ (T' : ℝ) := by
          dsimp only [T']
          exact_mod_cast le_max_right 1 (Nat.ceil (2 * (K : ℝ) * t))
        exact le_trans (Nat.le_ceil _) hceil_le
      have hm1 := mul_le_mul_of_nonneg_left hP_le (by positivity : 0 ≤ (K : ℝ))
      have hm2 := mul_le_mul_of_nonneg_right hT'_ge (Nat.cast_nonneg N)
      linarith
    exact_mod_cast h1
  exact thm5d_core N w C K d T' β P_max δ hN hw hC hK hd hT' hδ hβ1 hβw hβT hβN hβU
    hPotMax hCostCap h2K D M_init
    (fun i => IsDeltaValid (D i) δ (M_init i) ∅)
    (fun j _ M' _ _ X' => IsDeltaValid (D j) δ M' X')
    (fun i M _ x => d < (execTree M ((D i).tree (.lookup x))).2.2)
    (fun i s => allStepsDeltaValidFrom (D i) δ (M_init i) ∅ s ∧
      (execSeqFrom (D i) (M_init i) ∅ s).2.2.2 ≤ P_max)
    (fun _ _ _ _ h => Or.inl h)
    (fun i s₁ s₂ hg => by
      have h1 := allStepsDeltaValidFrom_prefix (D i) δ (M_init i) ∅ s₁ s₂ hg.1
      have h2 := hg.2
      rw [execSeqFrom_append] at h2
      dsimp only at h2
      exact ⟨h1, by omega⟩)
    (fun i hg => hg.1)
    (fun i st σ hs ha hg => multiApplyOp_alive_amq D M_init δ P_max st σ i hs ha hg)
    (fun i st hs ha hclean hg => by
      refine ⟨fun x => by have := hclean x; omega, ?_⟩
      have hlast : IsDeltaValid (D i) δ (execSeqFrom (D i) (M_init i) ∅ st.trace).1
          (applyOps ∅ st.trace) :=
        allStepsDeltaValidFrom_append (D i) δ (M_init i) ∅ st.trace [] (by simpa using hg.1)
      have hX : applyOps ∅ st.trace = st.setState := by
        rw [← execSeqFrom_setState (D i) (M_init i) ∅ st.trace, ← hs.1 i]
      rw [(hs.2 i ha).1, ← hX]
      exact hlast)
    (fun seq hval hdf hlo hhi => by
      obtain ⟨i, hi⟩ := hAll seq hval hdf hlo hhi
      refine ⟨i, hi.1, ?_⟩
      have hle : ((execSeqFrom (D i) (M_init i) ∅ seq).2.2.2 : ℝ) ≤ 2 * t * (N : ℝ) := by
        have hlen_r : (seq.length : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hhi
        have hm := mul_le_mul_of_nonneg_left hlen_r ht
        linarith [hi.2]
      exact Nat.le_floor hle)

private lemma tendsto_logN_div_logW :
    Filter.Tendsto
      (fun N : ℕ => Real.logb 2 (N : ℝ) / Real.logb 2 ((2 * Nat.ceil (Real.logb 2 (N : ℝ)) : ℕ) : ℝ))
      Filter.atTop Filter.atTop := by
  let w : ℕ → ℕ := fun N => 2 * Nat.ceil (Real.logb 2 (N : ℝ))
  have hlogN_atTop : Filter.Tendsto (fun N : ℕ => Real.logb 2 (N : ℝ)) Filter.atTop Filter.atTop := by
    have : (fun N : ℕ => Real.logb 2 (N : ℝ)) = fun N : ℕ => Real.log (N : ℝ) / Real.log 2 := rfl
    rw [this]
    exact Filter.Tendsto.atTop_div_const (Real.log_pos (by norm_num))
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hsub : Filter.Tendsto
      (fun N : ℕ => Real.logb 2 (w N : ℝ) / Real.logb 2 (N : ℝ)) Filter.atTop (nhds 0) := by
    have hbound : ∀ᶠ N : ℕ in Filter.atTop,
        0 ≤ Real.logb 2 (w N : ℝ) / Real.logb 2 (N : ℝ) ∧
        Real.logb 2 (w N : ℝ) / Real.logb 2 (N : ℝ) ≤
          4 * Real.logb 2 (Real.logb 2 (N : ℝ)) / Real.logb 2 (N : ℝ) := by
      filter_upwards [Filter.eventually_ge_atTop 16, hlogN_atTop.eventually_ge_atTop 16] with N hN h16
      have hlogw_nn : 0 ≤ Real.logb 2 (w N : ℝ) :=
        Real.logb_nonneg (by norm_num) (by
          have : (16 : ℝ) ≤ (w N : ℝ) := by dsimp [w]; push_cast; linarith [Nat.le_ceil (Real.logb 2 (N : ℝ))]
          linarith)
      refine ⟨div_nonneg hlogw_nn (by linarith), ?_⟩
      apply div_le_div_of_nonneg_right _ (by linarith)
      have hw_le : (w N : ℝ) ≤ (Real.logb 2 (N : ℝ)) ^ (4 : ℕ) := by
        have hcl : (Nat.ceil (Real.logb 2 (N : ℝ)) : ℝ) ≤ Real.logb 2 (N : ℝ) + 1 :=
          (Nat.ceil_lt_add_one (by linarith)).le
        have h1 : (w N : ℝ) ≤ 4 * Real.logb 2 (N : ℝ) := by dsimp [w]; push_cast; linarith
        have hx2 : 16 * Real.logb 2 (N : ℝ) ≤ (Real.logb 2 (N : ℝ)) ^ (2 : ℕ) := by nlinarith
        have hx4 : (Real.logb 2 (N : ℝ)) ^ (4 : ℕ) =
            (Real.logb 2 (N : ℝ)) ^ (2 : ℕ) * (Real.logb 2 (N : ℝ)) ^ (2 : ℕ) := by ring
        nlinarith
      have hlog_le := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by
        have : (16 : ℝ) ≤ (w N : ℝ) := by dsimp [w]; push_cast; linarith [Nat.le_ceil (Real.logb 2 (N : ℝ))]
        linarith) hw_le
      rw [Real.logb_pow] at hlog_le
      push_cast at hlog_le
      exact hlog_le
    have hll_div : Filter.Tendsto (fun N : ℕ => 4 * Real.logb 2 (Real.logb 2 (N : ℝ)) / Real.logb 2 (N : ℝ))
        Filter.atTop (nhds 0) := by
      have h0 : Filter.Tendsto (fun x : ℝ => Real.log x / x) Filter.atTop (nhds 0) := by
        simpa [Real.rpow_one] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 (by norm_num)
      have h1 : Filter.Tendsto (fun x : ℝ => (4 / Real.log 2) * (Real.log x / x)) Filter.atTop (nhds 0) := by
        simpa using h0.const_mul (4 / Real.log 2)
      have h2 := h1.comp hlogN_atTop
      refine h2.congr fun N => ?_
      dsimp [Real.logb]; ring
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hll_div
      (hbound.mono fun _ h => h.1) (hbound.mono fun _ h => h.2)
  refine Filter.tendsto_atTop.mpr fun B => ?_
  let B' : ℝ := max B 1
  have hB' : 0 < B' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hev := (tendsto_order.mp hsub).2 (1 / B') (by positivity)
  filter_upwards [hev, hlogN_atTop.eventually_ge_atTop 16] with N hlt h16
  have hw_ge2 : (2 : ℝ) ≤ (w N : ℝ) := by
    dsimp [w]; push_cast; linarith [Nat.le_ceil (Real.logb 2 (N : ℝ))]
  have hlogw_pos : 0 < Real.logb 2 (w N : ℝ) :=
    Real.logb_pos (by norm_num) (by linarith)
  have h1 : Real.logb 2 (w N : ℝ) ≤ (1 / B') * Real.logb 2 (N : ℝ) :=
    (div_le_iff₀ (by linarith)).mp hlt.le
  have h2 : B' * Real.logb 2 (w N : ℝ) ≤ Real.logb 2 (N : ℝ) := by
    have hm := mul_le_mul_of_nonneg_left h1 hB'.le
    have hcancel : B' * (1 / B' * Real.logb 2 (N : ℝ)) = Real.logb 2 (N : ℝ) := by
      rw [← mul_assoc, mul_one_div_cancel hB'.ne', one_mul]
    linarith
  have h3 : B' ≤ Real.logb 2 (N : ℝ) / Real.logb 2 (w N : ℝ) := (le_div_iff₀ hlogw_pos).mpr h2
  exact le_trans (le_max_left B 1) h3

/-- **Theorem 5(d)(2) (Linear-Space Amortized Randomness + Failure-Probability Bound):**
Matches `PROOF.md` Theorem 5(d)(2): for `w = 2 ⌈log₂ N⌉` and linear space `S ≤ C * N`, for all
sufficiently large `N` (depending on `C`), every randomized exact membership structure using `R`
random bits with failure probability `≤ γ < 1` and amortized cost `t ≥ 0` satisfies
`M₀ * max t 1 > (1/8) log₂ (log₂ (log₂ N / log₂ w)) - 1` (with `M₀ := ⌊γ * 2^R⌋ + 1`),
and whenever `(1/8) log₂ (log₂ Q) - 1 ≥ 2 * max t 1` and `γ > 0`,
`R > log₂ (1 / γ) + log₂ (((1/8) log₂ (log₂ Q) - 1) / (2 * max t 1))`. -/
theorem thm5d_random_bits_amortized_linear_space
    (C : ℕ) (hC : 1 ≤ C) :
    ∃ N₀ : ℕ, 16 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      let w : ℕ := 2 * Nat.ceil (Real.logb 2 (N : ℝ))
      ∀ S : ℕ, S ≤ C * N →
        ∀ R : ℕ, ∀ γ : ℝ, 0 ≤ γ → γ < 1 →
          ∀ t : ℝ, 0 ≤ t →
            ∀ (D : Fin (2 ^ R) → MembershipStructure w S)
              (M_init : Fin (2 ^ R) → Mem w S),
              (∀ seq : List (Op w),
                IsValidSeq N w seq → IsDeleteFreeDistinct seq →
                N ≤ seq.length → seq.length ≤ 2 * N →
                ((Finset.univ.filter fun σ : Fin (2 ^ R) =>
                    ¬ CorrectlyExecutesFromWithinAmortized (D σ) (M_init σ) seq t).card : ℝ) ≤
                  γ * (2 : ℝ) ^ R) →
              let M₀ : ℕ := Nat.floor (γ * (2 : ℝ) ^ R) + 1
              let Q : ℝ := Real.logb 2 (N : ℝ) / Real.logb 2 (w : ℝ)
              (1 / 8 : ℝ) * Real.logb 2 (Real.logb 2 Q) - 1 < (M₀ : ℝ) * max t 1 ∧
              (0 < γ → 2 * max t 1 ≤ (1 / 8 : ℝ) * Real.logb 2 (Real.logb 2 Q) - 1 →
                Real.logb 2 (1 / γ) +
                  Real.logb 2 (((1 / 8 : ℝ) * Real.logb 2 (Real.logb 2 Q) - 1) / (2 * max t 1)) <
                  (R : ℝ)) := by
  let w : ℕ → ℕ := fun N => 2 * Nat.ceil (Real.logb 2 (N : ℝ))
  let Q_fn : ℕ → ℝ := fun N => Real.logb 2 (N : ℝ) / Real.logb 2 (w N : ℝ)
  have hlogN_atTop : Filter.Tendsto (fun N : ℕ => Real.logb 2 (N : ℝ)) Filter.atTop Filter.atTop := by
    have : (fun N : ℕ => Real.logb 2 (N : ℝ)) = fun N : ℕ => Real.log (N : ℝ) / Real.log 2 := rfl
    rw [this]
    exact Filter.Tendsto.atTop_div_const (Real.log_pos (by norm_num))
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have h2 : ∀ᶠ N : ℕ in Filter.atTop,
      max (((2 ^ 64 : ℕ) : ℝ)) ((32 * Real.logb 2 (C : ℝ)) ^ (2 : ℕ)) ≤ Q_fn N :=
    tendsto_logN_div_logW.eventually_ge_atTop _
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
    (Filter.eventually_ge_atTop 16 |>.and (hlogN_atTop.eventually_ge_atTop 300000000 |>.and h2))
  refine ⟨max 16 N₁, le_max_left _ _, fun N hNge S hS R γ hγ0 hγ1 t ht D M_init hFail => ?_⟩
  obtain ⟨hN, hlogN_big, hQ_ge⟩ := hN₁ N (le_trans (le_max_right _ _) hNge)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  let M₀ : ℕ := Nat.floor (γ * (2 : ℝ) ^ R) + 1
  have hM₀_pos : 1 ≤ M₀ := Nat.succ_le_succ (Nat.zero_le _)
  have hM₀_le : M₀ ≤ 2 ^ R := by
    have hlt : γ * (2 : ℝ) ^ R < ((2 ^ R : ℕ) : ℝ) := by
      have hpos : (0 : ℝ) < (2 : ℝ) ^ R := by positivity
      simpa [one_mul] using mul_lt_mul_of_pos_right hγ1 hpos
    have hfl : Nat.floor (γ * (2 : ℝ) ^ R) < 2 ^ R := (Nat.floor_lt (by positivity)).mpr hlt
    omega
  let Q : ℝ := Q_fn N
  have hQ64 : ((2 ^ 64 : ℕ) : ℝ) ≤ Q := le_trans (le_max_left _ _) hQ_ge
  have hQC : (32 * Real.logb 2 (C : ℝ)) ^ (2 : ℕ) ≤ Q := le_trans (le_max_right _ _) hQ_ge
  have hQpos : 0 < Q := lt_of_lt_of_le (by norm_num) hQ64
  have hMain : (1 / 8 : ℝ) * Real.logb 2 (Real.logb 2 Q) - 1 < (M₀ : ℝ) * max t 1 := by
    by_contra hLe
    push Not at hLe
    have hw_ge_2log : 2 * Real.logb 2 (N : ℝ) ≤ (w N : ℝ) := by
      dsimp [w]; push_cast; linarith [Nat.le_ceil (Real.logb 2 (N : ℝ))]
    have hw_ge3e8 : 300000000 ≤ w N := by
      have : (300000000 : ℝ) ≤ (w N : ℝ) := by linarith
      exact_mod_cast this
    have hw_ceil : Nat.ceil (Real.logb 2 (N : ℝ)) + 2 ≤ w N := by
      have h4 : 4 ≤ Nat.ceil (Real.logb 2 (N : ℝ)) := by
        have : (4 : ℝ) ≤ (Nat.ceil (Real.logb 2 (N : ℝ)) : ℝ) :=
          le_trans (by linarith) (Nat.le_ceil _)
        exact_mod_cast this
      dsimp [w]; omega
    have hlogw_ge1 : (1 : ℝ) ≤ Real.logb 2 (w N : ℝ) := by
      calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
        _ ≤ Real.logb 2 (w N : ℝ) :=
            Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast (show 2 ≤ w N by omega))
    have hlogQ_ge64 : (64 : ℝ) ≤ Real.logb 2 Q := by
      have h264 : ((2 ^ 64 : ℕ) : ℝ) = (2 : ℝ) ^ (64 : ℕ) := by norm_num
      calc (64 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (64 : ℕ)) := by
            rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]; norm_num
        _ ≤ Real.logb 2 Q := Real.logb_le_logb_of_le (by norm_num) (by positivity) (by rwa [← h264])
    have hQ_le_logN : Q ≤ Real.logb 2 (N : ℝ) :=
      div_le_self (by linarith) hlogw_ge1
    let d : ℕ := Nat.floor (4 * (M₀ : ℝ) * t) + 1
    have hd_le : (d : ℝ) ≤ (1 / 2 : ℝ) * Real.logb 2 (Real.logb 2 Q) - 3 := by
      have hfl : (Nat.floor (4 * (M₀ : ℝ) * t) : ℝ) ≤ 4 * (M₀ : ℝ) * t := Nat.floor_le (by positivity)
      have hmt : (M₀ : ℝ) * t ≤ (M₀ : ℝ) * max t 1 :=
        mul_le_mul_of_nonneg_left (le_max_left t 1) (by positivity)
      dsimp [d]; push_cast; linarith
    have hM₀_ub : (M₀ : ℝ) ≤ (1 / 8 : ℝ) * Real.logb 2 (Real.logb 2 Q) := by
      have h1' : (M₀ : ℝ) ≤ (M₀ : ℝ) * max t 1 :=
        le_mul_of_one_le_right (by positivity) (le_max_right t 1)
      linarith
    have h2M₀ : 2 * M₀ ≤ N - 1 := by
      have hll : Real.logb 2 (Real.logb 2 Q) ≤ Real.logb 2 (N : ℝ) :=
        le_trans (logb_le_self_pos (by linarith)) (le_trans (logb_le_self_pos hQpos) hQ_le_logN)
      have hlog_le_N : Real.logb 2 (N : ℝ) ≤ (N : ℝ) := logb_le_self_pos hNpos
      have hr2 : 2 * M₀ + 1 ≤ N := by
        have : ((2 * M₀ + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by push_cast; linarith
        exact_mod_cast this
      omega
    -- Bound `depthExp d ≤ Q ^ (1 / 8)`
    have hEd_le : (depthExp d : ℝ) ≤ Q ^ (1 / 8 : ℝ) := by
      have h2d : (2 : ℝ) ^ d ≤ (1 / 8 : ℝ) * Real.sqrt (Real.logb 2 Q) := by
        have h1' : (2 : ℝ) ^ (d : ℝ) ≤ (2 : ℝ) ^ ((1 / 2 : ℝ) * Real.logb 2 (Real.logb 2 Q) - 3) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hd_le
        rw [Real.rpow_natCast] at h1'
        have h2' : (2 : ℝ) ^ ((1 / 2 : ℝ) * Real.logb 2 (Real.logb 2 Q) - 3) =
            (1 / 8 : ℝ) * Real.sqrt (Real.logb 2 Q) := by
          rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2),
            show (2 : ℝ) ^ (3 : ℝ) = 8 by norm_num, div_eq_mul_inv, mul_comm, ← one_div]
          congr 1
          rw [mul_comm (1 / 2 : ℝ), Real.rpow_mul (by norm_num),
            Real.rpow_logb (by norm_num) (by norm_num) (by linarith), Real.sqrt_eq_rpow]
        linarith
      have hsqrt_le : Real.sqrt (Real.logb 2 Q) ≤ (1 / 8 : ℝ) * Real.logb 2 Q := by
        have hsq : Real.sqrt (Real.logb 2 Q) * Real.sqrt (Real.logb 2 Q) = Real.logb 2 Q :=
          Real.mul_self_sqrt (by linarith)
        have hge8 : (8 : ℝ) ≤ Real.sqrt (Real.logb 2 Q) := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 8)]
          exact Real.sqrt_le_sqrt (by norm_num; linarith)
        have hm := mul_le_mul_of_nonneg_right hge8 (Real.sqrt_nonneg (Real.logb 2 Q))
        linarith
      have h8_2d : (8 : ℝ) * (2 : ℝ) ^ d ≤ (1 / 8 : ℝ) * Real.logb 2 Q := by linarith
      calc (depthExp d : ℝ)
          ≤ (2 : ℝ) ^ (8 * 2 ^ d) := depthExp_le_two_pow_eight d
        _ = (2 : ℝ) ^ ((8 : ℝ) * (2 : ℝ) ^ d) := by rw [← Real.rpow_natCast]; push_cast; rfl
        _ ≤ (2 : ℝ) ^ ((1 / 8 : ℝ) * Real.logb 2 Q) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) h8_2d
        _ = Q ^ (1 / 8 : ℝ) := by
            rw [mul_comm, Real.rpow_mul (by norm_num),
              Real.rpow_logb (by norm_num) (by norm_num) hQpos]
    -- Choose `β := w N ^ 2`
    let β : ℕ := w N ^ 2
    have hβ1 : 1000000 ≤ β := by dsimp [β]; nlinarith
    have hβw : w N ≤ β := by dsimp [β]; nlinarith
    have hT'_le_d1 : max 1 (Nat.ceil (2 * (M₀ : ℝ) * t)) ≤ d + 1 := by
      apply max_le (by omega)
      have h1' : (Nat.ceil (2 * (M₀ : ℝ) * t) : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by
        have hcl := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * (M₀ : ℝ) * t)).le
        have hfl := Nat.lt_floor_add_one (4 * (M₀ : ℝ) * t)
        dsimp [d]; push_cast; linarith
      exact_mod_cast h1'
    have hβT : 1000000 * 21 ^ d * max 1 (Nat.ceil (2 * (M₀ : ℝ) * t)) ≤ β := by
      have hwpos : 0 < (w N : ℝ) := by exact_mod_cast (show 0 < w N by omega)
      have hlogQ_le_logw : Real.logb 2 Q ≤ Real.logb 2 (w N : ℝ) := by
        apply Real.logb_le_logb_of_le (by norm_num) hQpos
        linarith
      have h21_lt : (21 : ℝ) ≤ (2 : ℝ) ^ (5 : ℕ) := by norm_num
      have h5d : (5 : ℝ) * (d : ℝ) ≤ (5 / 2 : ℝ) * Real.logb 2 (Real.logb 2 Q) := by linarith
      have h21d_le : (21 : ℝ) ^ d ≤ (Real.logb 2 (w N : ℝ)) ^ (3 : ℕ) := by
        have hp : (21 : ℝ) ^ d ≤ (Real.logb 2 Q) ^ (5 / 2 : ℝ) := by
          calc (21 : ℝ) ^ d
              ≤ ((2 : ℝ) ^ (5 : ℕ)) ^ d := pow_le_pow_left₀ (by norm_num) h21_lt d
            _ = (2 : ℝ) ^ ((5 : ℝ) * (d : ℝ)) := by
                rw [← pow_mul, ← Real.rpow_natCast]; push_cast; rfl
            _ ≤ (2 : ℝ) ^ ((5 / 2 : ℝ) * Real.logb 2 (Real.logb 2 Q)) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) h5d
            _ = (Real.logb 2 Q) ^ (5 / 2 : ℝ) := by
                rw [mul_comm, Real.rpow_mul (by norm_num),
                  Real.rpow_logb (by norm_num) (by norm_num) (by linarith)]
        calc (21 : ℝ) ^ d
            ≤ (Real.logb 2 Q) ^ (5 / 2 : ℝ) := hp
          _ ≤ (Real.logb 2 (w N : ℝ)) ^ (5 / 2 : ℝ) :=
              Real.rpow_le_rpow (by linarith) hlogQ_le_logw (by norm_num)
          _ ≤ (Real.logb 2 (w N : ℝ)) ^ (3 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hlogw_ge1 (by norm_num)
          _ = (Real.logb 2 (w N : ℝ)) ^ (3 : ℕ) := Real.rpow_natCast _ 3
      have hd1_le : ((d + 1 : ℕ) : ℝ) ≤ Real.logb 2 (w N : ℝ) := by
        have h1' : Real.logb 2 (Real.logb 2 Q) ≤ Real.logb 2 Q := logb_le_self_pos (by linarith)
        push_cast; linarith
      have hlogw_4 : (Real.logb 2 (w N : ℝ)) ^ (4 : ℕ) ≤ 256 * (w N : ℝ) := by
        have hqpos : 0 < (w N : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hwpos _
        have hpow : ((w N : ℝ) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = (w N : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hwpos.le]; norm_num
        have hlog4 : Real.logb 2 (w N : ℝ) = 4 * Real.logb 2 ((w N : ℝ) ^ (1 / 4 : ℝ)) := by
          conv_lhs => rw [← hpow]
          rw [Real.logb_pow]; push_cast; rfl
        have hle : Real.logb 2 (w N : ℝ) ≤ 4 * (w N : ℝ) ^ (1 / 4 : ℝ) := by
          linarith [logb_le_self_pos hqpos]
        have hp := pow_le_pow_left₀ (by linarith) hle 4
        have h256 : (4 * (w N : ℝ) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = 256 * (w N : ℝ) := by
          rw [mul_pow, hpow]; norm_num
        linarith
      have hprod_r : ((1000000 * 21 ^ d * (d + 1) : ℕ) : ℝ) ≤ (β : ℝ) := by
        dsimp [β]; push_cast
        have h1' : (21 : ℝ) ^ d * ((d : ℝ) + 1) ≤ (Real.logb 2 (w N : ℝ)) ^ (4 : ℕ) := by
          have hm := mul_le_mul h21d_le (by push_cast at hd1_le; exact hd1_le) (by positivity) (by positivity)
          have heq : (Real.logb 2 (w N : ℝ)) ^ (3 : ℕ) * Real.logb 2 (w N : ℝ) =
              (Real.logb 2 (w N : ℝ)) ^ (4 : ℕ) := by ring
          linarith
        have h2' : (1000000 : ℝ) * ((21 : ℝ) ^ d * ((d : ℝ) + 1)) ≤ 256000000 * (w N : ℝ) := by linarith
        have hw3 : (256000000 : ℝ) ≤ (w N : ℝ) := by exact_mod_cast (show 256000000 ≤ w N by omega)
        have h3' := mul_le_mul_of_nonneg_right hw3 hwpos.le
        have hsq : (w N : ℝ) * (w N : ℝ) = (w N : ℝ) ^ (2 : ℕ) := by ring
        linarith
      have hprod_n : 1000000 * 21 ^ d * (d + 1) ≤ β := by exact_mod_cast hprod_r
      exact le_trans (Nat.mul_le_mul_left _ hT'_le_d1) hprod_n
    -- Bound `depthExp d * log₂ β ≤ (1/4) log₂ N`
    have hQ78 : (8 : ℝ) ≤ Q ^ (7 / 8 : ℝ) := by
      have h264 : ((2 ^ 64 : ℕ) : ℝ) = (2 : ℝ) ^ (64 : ℝ) := by norm_num
      have h1' : ((2 ^ 64 : ℕ) : ℝ) ^ (7 / 8 : ℝ) ≤ Q ^ (7 / 8 : ℝ) :=
        Real.rpow_le_rpow (by norm_num) hQ64 (by norm_num)
      have h2' : ((2 ^ 64 : ℕ) : ℝ) ^ (7 / 8 : ℝ) = (2 : ℝ) ^ (56 : ℕ) := by
        rw [h264, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast]; norm_num
      have h3' : (8 : ℝ) ≤ (2 : ℝ) ^ (56 : ℕ) := by norm_num
      linarith
    have hEd_logβ : (depthExp d : ℝ) * Real.logb 2 (β : ℝ) ≤ (1 / 4 : ℝ) * Real.logb 2 (N : ℝ) := by
      have hlogβ : Real.logb 2 (β : ℝ) = 2 * Real.logb 2 (w N : ℝ) := by
        dsimp [β]; push_cast; rw [Real.logb_pow]; push_cast; rfl
      rw [hlogβ]
      have hQ_eq : Q * Real.logb 2 (w N : ℝ) = Real.logb 2 (N : ℝ) :=
        div_mul_cancel₀ _ (by linarith)
      have hsplit : Q ^ (1 / 8 : ℝ) * Q ^ (7 / 8 : ℝ) = Q := by
        rw [← Real.rpow_add hQpos]; norm_num
      have h1' : 2 * Q ^ (1 / 8 : ℝ) ≤ (1 / 4 : ℝ) * Q := by
        have hm := mul_le_mul_of_nonneg_left hQ78 (by positivity : 0 ≤ Q ^ (1 / 8 : ℝ))
        linarith
      have h2' : (depthExp d : ℝ) * (2 * Real.logb 2 (w N : ℝ)) ≤
          2 * Q ^ (1 / 8 : ℝ) * Real.logb 2 (w N : ℝ) := by
        have hm := mul_le_mul_of_nonneg_right hEd_le (by linarith : 0 ≤ 2 * Real.logb 2 (w N : ℝ))
        linarith
      have h3' := mul_le_mul_of_nonneg_right h1' (by linarith : 0 ≤ Real.logb 2 (w N : ℝ))
      linarith
    have hβN : β ^ depthExp d ≤ N := by
      have hβpos : (0 : ℝ) < (β : ℝ) := by exact_mod_cast (show 0 < β by omega)
      have hr : ((β ^ depthExp d : ℕ) : ℝ) ≤ (N : ℝ) := by
        push_cast
        have hl : (β : ℝ) ^ depthExp d = (2 : ℝ) ^ ((depthExp d : ℝ) * Real.logb 2 (β : ℝ)) := by
          rw [mul_comm, Real.rpow_mul (by norm_num),
            Real.rpow_logb (by norm_num) (by norm_num) hβpos, Real.rpow_natCast]
        have hr' : (N : ℝ) = (2 : ℝ) ^ Real.logb 2 (N : ℝ) :=
          (Real.rpow_logb (by norm_num) (by norm_num) hNpos).symm
        rw [hl, hr']
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      exact_mod_cast hr
    have hd_logM₀ : (d : ℝ) * Real.logb 2 (M₀ : ℝ) ≤ (1 / 4 : ℝ) * Real.logb 2 (N : ℝ) := by
      have hM₀_le_β : (M₀ : ℝ) ≤ (β : ℝ) := by
        have : M₀ ≤ w N := by
          have hll : Real.logb 2 (Real.logb 2 Q) ≤ Real.logb 2 (N : ℝ) :=
            le_trans (logb_le_self_pos (by linarith)) (le_trans (logb_le_self_pos hQpos) hQ_le_logN)
          have : (M₀ : ℝ) ≤ (w N : ℝ) := by linarith
          exact_mod_cast this
        exact_mod_cast le_trans this hβw
      have hlogM₀ : Real.logb 2 (M₀ : ℝ) ≤ Real.logb 2 (β : ℝ) :=
        Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hM₀_pos) hM₀_le_β
      have hd_le_E : (d : ℝ) ≤ (depthExp d : ℝ) := by exact_mod_cast d_le_depthExp d
      have h1' := mul_le_mul hd_le_E hlogM₀
        (Real.logb_nonneg (by norm_num) (by exact_mod_cast hM₀_pos)) (by positivity)
      exact le_trans h1' hEd_logβ
    have hd_logC : (d : ℝ) * Real.logb 2 (C : ℝ) ≤ (1 / 8 : ℝ) * Real.logb 2 (N : ℝ) := by
      have hlogC_nn : 0 ≤ Real.logb 2 (C : ℝ) :=
        Real.logb_nonneg (by norm_num) (by exact_mod_cast hC)
      have hC_sqrt : 32 * Real.logb 2 (C : ℝ) ≤ Real.sqrt Q := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ 32 * Real.logb 2 (C : ℝ))]
        exact Real.sqrt_le_sqrt hQC
      have hd_q : (d : ℝ) ≤ 2 * Q ^ (1 / 4 : ℝ) := by
        have hll := logb_logb_le_two_rpow_quarter hQ64
        linarith
      have hQ34_le : Q ^ (1 / 4 : ℝ) * Real.sqrt Q ≤ Q := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hQpos]
        have hQ1 : (1 : ℝ) ≤ Q := le_trans (by norm_num) hQ64
        calc Q ^ ((1 / 4 : ℝ) + 1 / 2)
            ≤ Q ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hQ1 (by norm_num)
          _ = Q := Real.rpow_one _
      have h1' : (d : ℝ) * (32 * Real.logb 2 (C : ℝ)) ≤ 2 * Q := by
        have hm := mul_le_mul hd_q hC_sqrt (by positivity) (by positivity)
        linarith
      linarith
    have hβU : (N : ℝ) * ((M₀ * C : ℕ) : ℝ) ^ d * (β : ℝ) ^ depthExp d ≤ (2 : ℝ) ^ w N := by
      have hβpos : (0 : ℝ) < (β : ℝ) := by exact_mod_cast (show 0 < β by omega)
      have hM₀_r : (0 : ℝ) < (M₀ : ℝ) := by exact_mod_cast hM₀_pos
      have hC_r : (0 : ℝ) < (C : ℝ) := by exact_mod_cast hC
      have hl : (N : ℝ) * ((M₀ * C : ℕ) : ℝ) ^ d * (β : ℝ) ^ depthExp d =
          (2 : ℝ) ^ (Real.logb 2 (N : ℝ) + (d : ℝ) * Real.logb 2 (M₀ : ℝ) +
            (d : ℝ) * Real.logb 2 (C : ℝ) + (depthExp d : ℝ) * Real.logb 2 (β : ℝ)) := by
        rw [Real.rpow_add (by norm_num), Real.rpow_add (by norm_num), Real.rpow_add (by norm_num)]
        have h0' : (2 : ℝ) ^ Real.logb 2 (N : ℝ) = (N : ℝ) :=
          Real.rpow_logb (by norm_num) (by norm_num) hNpos
        have h1' : (2 : ℝ) ^ ((d : ℝ) * Real.logb 2 (M₀ : ℝ)) = (M₀ : ℝ) ^ d := by
          rw [mul_comm, Real.rpow_mul (by norm_num),
            Real.rpow_logb (by norm_num) (by norm_num) hM₀_r, Real.rpow_natCast]
        have h2' : (2 : ℝ) ^ ((d : ℝ) * Real.logb 2 (C : ℝ)) = (C : ℝ) ^ d := by
          rw [mul_comm, Real.rpow_mul (by norm_num),
            Real.rpow_logb (by norm_num) (by norm_num) hC_r, Real.rpow_natCast]
        have h3' : (2 : ℝ) ^ ((depthExp d : ℝ) * Real.logb 2 (β : ℝ)) = (β : ℝ) ^ depthExp d := by
          rw [mul_comm, Real.rpow_mul (by norm_num),
            Real.rpow_logb (by norm_num) (by norm_num) hβpos, Real.rpow_natCast]
        rw [h0', h1', h2', h3']; push_cast; ring
      rw [hl, ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    let D' : Fin M₀ → MembershipStructure (w N) (C * N) :=
      fun i => embedStructure hS (D (Fin.castLE hM₀_le i))
    let M' : Fin M₀ → Mem (w N) (C * N) :=
      fun i => padMem_embed hS (M_init (Fin.castLE hM₀_le i))
    obtain ⟨seq, hval, hdf, hlo, hhi, hBad⟩ :=
      thm5d_ensemble_amortized_exact N (w N) C M₀ β t hN hw_ceil hC hM₀_pos h2M₀ ht
        hβ1 hβw hβT hβN hβU D' M'
    obtain ⟨i, hiGood⟩ := exists_good_in_prefix hγ0 hγ1 (hFail seq hval hdf hlo hhi)
    have hiGood' : CorrectlyExecutesFromWithinAmortized (D' i) (M' i) seq t := by
      rwa [correctlyExecutesFromWithinAmortized_embed]
    exact hBad i hiGood'
  refine ⟨hMain, ?_⟩
  intro hγ_pos hthr
  have hmax_pos : (0 : ℝ) < max t 1 := lt_of_lt_of_le zero_lt_one (le_max_right t 1)
  have hM₀_gt2 : (2 : ℝ) < (M₀ : ℝ) := by
    have hlt : 2 * max t 1 < (M₀ : ℝ) * max t 1 := lt_of_le_of_lt hthr hMain
    nlinarith
  have hM₀_ge3 : 3 ≤ M₀ := by
    have : (2 : ℕ) < M₀ := by exact_mod_cast hM₀_gt2
    omega
  have hγ2R_ge : (1 / 2 : ℝ) * (M₀ : ℝ) ≤ γ * (2 : ℝ) ^ R := by
    have hfl : (Nat.floor (γ * (2 : ℝ) ^ R) : ℝ) ≤ γ * (2 : ℝ) ^ R := Nat.floor_le (by positivity)
    have hM₀_eq : (M₀ : ℝ) = (Nat.floor (γ * (2 : ℝ) ^ R) : ℝ) + 1 := by
      dsimp [M₀]; push_cast; rfl
    have hM3 : (3 : ℝ) ≤ (M₀ : ℝ) := by exact_mod_cast hM₀_ge3
    linarith
  have hnum_pos : (0 : ℝ) < (1 / 8 : ℝ) * Real.logb 2 (Real.logb 2 Q) - 1 := by linarith
  have hlt : ((1 / 8 : ℝ) * Real.logb 2 (Real.logb 2 Q) - 1) / (2 * max t 1) < γ * (2 : ℝ) ^ R := by
    rw [div_lt_iff₀ (by positivity)]
    have hm := mul_le_mul_of_nonneg_right hγ2R_ge hmax_pos.le
    linarith
  have hlog := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity) hlt
  rw [Real.logb_mul hγ_pos.ne' (by positivity), Real.logb_pow,
    Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at hlog
  have hinv : Real.logb 2 (1 / γ) = -Real.logb 2 γ := by rw [one_div, Real.logb_inv]
  linarith

end CellProbeMembership.Internal
