import Solution.Endgame

/-!
# Delta-Replay Polynomial-Space & Deterministic AMQ Lower Bounds

Formalizes all main lower-bound theorems from the Delta-Replay extension (`PROOF.md`) on top of
the space-independent, AMQ-aware inductive engine (`Solution.DepthCollapse`, `Solution.Params`,
`Solution.InductiveBound`, `Solution.CleanState`, `Solution.Endgame`):

1. **Exact space embedding & arbitrary initial memory** (`embedStructure`, `relabelStructure`):
   removes any restriction that space `S` be a multiple of `N` or that initial memory be all-zero.
2. **Theorem 1(a)–(b)** (`theorem1a_delta_amq_cell_changes`,
   `theorem1a_delta_amq_worst_case_query`, `theorem1b_delta_amq_amortized_query`): general space
   `S = C * N` (with **no `C ≤ β`**) and `δ`-AMQ worst-case (both pure-insertion total cell
   changes from arbitrary `M_init` and amortized probes) and amortized query trade-offs.
3. **Theorem 3(b)** (`thm3b_poly_space_sharp_d_probe_cell_changes`,
   `thm3b_poly_space_sharp_d_probe`, `thm3b_poly_space_sharp_d_probe_amortized`): sharp `d`-probe
   polynomial-space threshold `w ≥ ((c - 1) * d + 1 + η) * log₂ N` for any constant `c > 1`,
   `S ≤ N^c` (total cell changes from arbitrary `M_init`, worst-case probes, and amortized probes).
4. **Corollary 2(a)–(c)** (`cor2a_superlinear_space_cell_changes`,
   `cor2a_superlinear_space_worst_case`, `cor2b_superlinear_space_sharp_amortized`,
   `cor2c_superlinear_space_uniform`): tight `Ω(1 / ε)` superlinear-space bound for
   `w = 2 ⌈log₂ N⌉`, `S ≤ N^(1 + ε)`, including uniform-in-`ε` quantitative bound.
5. **Theorem 3(a)** (`thm3a_poly_space_superconstant`, `thm3a_poly_space_quantitative`,
   `thm3a_poly_space_long_with_deletions`): superconstant and explicit quantitative amortized
   lower bounds in polynomial space `S ≤ N^c`, including arbitrarily long sequences with
   deletions, arbitrary initial memory `M_init`, and arbitrary additive start-up credit `P_credit`.
6. **Theorem 4(a)** (`thm4a_amq_quantitative`, `thm4a_amq_headroom_superconstant`,
   `thm4a_amq_linear_space_quantitative`, `thm4a_amq_linear_space_polylog_barrier`): unified
   space + false-positive lower bounds for deterministic dynamic `δ`-AMQ structures via the
   generalized headroom `amqHeadroom`.
-/

namespace CellProbeMembership.Internal

/-! ## 1. Exact Space Embedding (`S ≤ S'`) -/

/-- Restrict a memory state of `S'` cells to its first `S` cells (`S ≤ S'`). -/
def restrictMem {w S S' : ℕ} (hS : S ≤ S') (M : Mem w S') : Mem w S :=
  fun a => M (Fin.castLE hS a)

@[simp]
theorem restrictMem_zeroMem {w S S' : ℕ} (hS : S ≤ S') :
    restrictMem hS (zeroMem w S') = zeroMem w S := rfl

theorem restrictMem_updateMem {w S S' : ℕ} (hS : S ≤ S') (M : Mem w S')
    (a : Fin S) (v : Fin (2 ^ w)) :
    restrictMem hS (updateMem M (Fin.castLE hS a) v) = updateMem (restrictMem hS M) a v := by
  funext a'
  simp only [restrictMem, updateMem]
  have hiff : Fin.castLE hS a' = Fin.castLE hS a ↔ a' = a := by
    constructor
    · intro h; exact Fin.ext (by simpa using congrArg Fin.val h)
    · intro h; rw [h]
  by_cases h : a' = a
  · simp [h]
  · have h' : Fin.castLE hS a' ≠ Fin.castLE hS a := fun hc => h (hiff.mp hc)
    simp [h, h']

/-- Embed a decision tree over `S` cells into `S'` cells (`S ≤ S'`). -/
def embedTree {w S S' : ℕ} (hS : S ≤ S') : DecisionTree w S → DecisionTree w S'
  | .halt y => .halt y
  | .read a next => .read (Fin.castLE hS a) (fun v => embedTree hS (next v))
  | .write a v next => .write (Fin.castLE hS a) v (embedTree hS next)

theorem execTree_embedTree {w S S' : ℕ} (hS : S ≤ S') (M : Mem w S') (t : DecisionTree w S) :
    restrictMem hS (execTree M (embedTree hS t)).1 = (execTree (restrictMem hS M) t).1 ∧
    (execTree M (embedTree hS t)).2 = (execTree (restrictMem hS M) t).2 := by
  induction t generalizing M with
  | halt y => exact ⟨rfl, rfl⟩
  | read a next ih =>
      obtain ⟨h1, h2⟩ := ih (M (Fin.castLE hS a)) M
      refine ⟨h1, ?_⟩
      dsimp only [embedTree, execTree, restrictMem] at h2 ⊢
      rw [congrArg Prod.fst h2, congrArg Prod.snd h2]
  | write a v next ih =>
      obtain ⟨h1, h2⟩ := ih (updateMem M (Fin.castLE hS a) v)
      rw [restrictMem_updateMem] at h1 h2
      refine ⟨h1, ?_⟩
      dsimp only [embedTree, execTree] at h2 ⊢
      rw [congrArg Prod.fst h2, congrArg Prod.snd h2]

/-- Embed a membership structure using `S` cells into `S'` cells (`S ≤ S'`). -/
def embedStructure {w S S' : ℕ} (hS : S ≤ S') (D : MembershipStructure w S) :
    MembershipStructure w S' where
  tree := fun σ => embedTree hS (D.tree σ)

theorem execSeqFrom_embedStructure {w S S' : ℕ} (hS : S ≤ S') (D : MembershipStructure w S)
    (M : Mem w S') (X : Finset (Fin (2 ^ w))) (seq : List (Op w)) :
    restrictMem hS (execSeqFrom (embedStructure hS D) M X seq).1 =
      (execSeqFrom D (restrictMem hS M) X seq).1 ∧
    (execSeqFrom (embedStructure hS D) M X seq).2 =
      (execSeqFrom D (restrictMem hS M) X seq).2 := by
  induction seq generalizing M X with
  | nil => exact ⟨rfl, rfl⟩
  | cons σ rest ih =>
      have ht := execTree_embedTree hS M (D.tree σ)
      obtain ⟨h1, h2⟩ := ih (execTree M (embedTree hS (D.tree σ))).1 (applyOp X σ)
      rw [ht.1] at h1 h2
      refine ⟨h1, ?_⟩
      change (_, _, _) = (_, _, _)
      have htree : (embedStructure hS D).tree σ = embedTree hS (D.tree σ) := rfl
      have hout : (execTree M (embedTree hS (D.tree σ))).2.1 =
          (execTree (restrictMem hS M) (D.tree σ)).2.1 := congrArg Prod.fst ht.2
      have hpr : (execTree M (embedTree hS (D.tree σ))).2.2 =
          (execTree (restrictMem hS M) (D.tree σ)).2.2 := congrArg Prod.snd ht.2
      simp only [htree]
      rw [hout, hpr, congrArg Prod.fst h2, congrArg (fun p => p.2.1) h2,
        congrArg (fun p => p.2.2) h2]

theorem allLookupsBoundedFrom_embedStructure {w S S' : ℕ} (hS : S ≤ S')
    (D : MembershipStructure w S) (M : Mem w S') (d : ℕ) (seq : List (Op w)) :
    allLookupsBoundedFrom (embedStructure hS D) M d seq ↔
      allLookupsBoundedFrom D (restrictMem hS M) d seq := by
  induction seq generalizing M with
  | nil => simp [allLookupsBoundedFrom]
  | cons σ rest ih =>
      have ht := execTree_embedTree hS M (D.tree σ)
      have hpr : (execTree M (embedTree hS (D.tree σ))).2.2 =
          (execTree (restrictMem hS M) (D.tree σ)).2.2 := congrArg Prod.snd ht.2
      have htree : (embedStructure hS D).tree σ = embedTree hS (D.tree σ) := rfl
      dsimp only [allLookupsBoundedFrom]
      rw [htree, hpr, ih, ht.1]

theorem isDeltaValid_embedStructure {w S S' : ℕ} (hS : S ≤ S')
    (D : MembershipStructure w S) (δ : ℝ) (M : Mem w S') (X : Finset (Fin (2 ^ w))) :
    IsDeltaValid (embedStructure hS D) δ M X ↔ IsDeltaValid D δ (restrictMem hS M) X := by
  have hout : ∀ x : Fin (2 ^ w),
      (execTree M ((embedStructure hS D).tree (.lookup x))).2.1 =
        (execTree (restrictMem hS M) (D.tree (.lookup x))).2.1 :=
    fun x => congrArg Prod.fst (execTree_embedTree hS M (D.tree (.lookup x))).2
  simp only [IsDeltaValid, hout]

theorem allStepsDeltaValidFrom_embedStructure {w S S' : ℕ} (hS : S ≤ S')
    (D : MembershipStructure w S) (δ : ℝ) (M : Mem w S')
    (X : Finset (Fin (2 ^ w))) (seq : List (Op w)) :
    allStepsDeltaValidFrom (embedStructure hS D) δ M X seq ↔
      allStepsDeltaValidFrom D δ (restrictMem hS M) X seq := by
  induction seq generalizing M X with
  | nil => exact isDeltaValid_embedStructure hS D δ M X
  | cons σ rest ih =>
      have ht := execTree_embedTree hS M (D.tree σ)
      simp only [allStepsDeltaValidFrom, embedStructure]
      rw [← embedStructure, isDeltaValid_embedStructure hS D δ M X, ih, ht.1]

theorem correctlyExecutesWithinAmortized_embedStructure {w S S' : ℕ} (hS : S ≤ S')
    (D : MembershipStructure w S) (seq : List (Op w)) (T : ℝ) :
    CorrectlyExecutesWithinAmortized (embedStructure hS D) seq T ↔
      CorrectlyExecutesWithinAmortized D seq T := by
  have h := (execSeqFrom_embedStructure hS D (zeroMem w S') ∅ seq).2
  rw [restrictMem_zeroMem] at h
  simp only [CorrectlyExecutesWithinAmortized, h]

theorem correctlyExecutesAsymmetric_embedStructure {w S S' : ℕ} (hS : S ≤ S')
    (D : MembershipStructure w S) (seq : List (Op w)) (tu tq : ℝ) :
    CorrectlyExecutesAsymmetric (embedStructure hS D) seq tu tq ↔
      CorrectlyExecutesAsymmetric D seq tu tq := by
  have h := (execSeqFrom_embedStructure hS D (zeroMem w S') ∅ seq).2
  rw [restrictMem_zeroMem] at h
  simp only [CorrectlyExecutesAsymmetric, h]

theorem correctlyExecutesWorstCaseQuery_embedStructure {w S S' : ℕ} (hS : S ≤ S')
    (D : MembershipStructure w S) (seq : List (Op w)) (tu : ℝ) (d : ℕ) :
    CorrectlyExecutesWorstCaseQuery (embedStructure hS D) seq tu d ↔
      CorrectlyExecutesWorstCaseQuery D seq tu d := by
  have h := (execSeqFrom_embedStructure hS D (zeroMem w S') ∅ seq).2
  have hb := allLookupsBoundedFrom_embedStructure hS D (zeroMem w S') d seq
  rw [restrictMem_zeroMem] at h hb
  simp only [CorrectlyExecutesWorstCaseQuery, h, hb]

theorem correctlyExecutesDeltaAMQWithinAmortized_embedStructure {w S S' : ℕ} (hS : S ≤ S')
    (D : MembershipStructure w S) (δ : ℝ) (seq : List (Op w)) (T : ℝ) :
    CorrectlyExecutesDeltaAMQWithinAmortized (embedStructure hS D) δ seq T ↔
      CorrectlyExecutesDeltaAMQWithinAmortized D δ seq T := by
  have h := (execSeqFrom_embedStructure hS D (zeroMem w S') ∅ seq).2
  have hd := allStepsDeltaValidFrom_embedStructure hS D δ (zeroMem w S') ∅ seq
  rw [restrictMem_zeroMem] at h hd
  simp only [CorrectlyExecutesDeltaAMQWithinAmortized, h, hd]

/-! ## 2. Arbitrary Initial Memory Relabeling (`M_init`) -/

/-- Involutive word swap exchanging `0` and `c`. -/
def swap0 {w : ℕ} (c v : Fin (2 ^ w)) : Fin (2 ^ w) :=
  if v = 0 then c else if v = c then 0 else v

@[simp]
theorem swap0_zero {w : ℕ} (c : Fin (2 ^ w)) : swap0 c 0 = c := by
  simp [swap0]

@[simp]
theorem swap0_swap0 {w : ℕ} (c v : Fin (2 ^ w)) : swap0 c (swap0 c v) = v := by
  unfold swap0
  split_ifs <;> simp_all

/-- Pointwise memory relabeling mapping `zeroMem w S` to `M_init`. -/
def relabelMem {w S : ℕ} (M_init M : Mem w S) : Mem w S :=
  fun a => swap0 (M_init a) (M a)

@[simp]
theorem relabelMem_zeroMem {w S : ℕ} (M_init : Mem w S) :
    relabelMem M_init (zeroMem w S) = M_init := by
  funext a; simp [relabelMem, zeroMem]

theorem relabelMem_updateMem {w S : ℕ} (M_init M : Mem w S) (a : Fin S) (v : Fin (2 ^ w)) :
    relabelMem M_init (updateMem M a (swap0 (M_init a) v)) =
      updateMem (relabelMem M_init M) a v := by
  funext a'
  simp only [relabelMem, updateMem]
  split_ifs with h
  · subst h; exact swap0_swap0 (M_init a') v
  · rfl

/-- Relabel a decision tree so that starting from `zeroMem` simulates `t` starting from `M_init`. -/
def relabelTree {w S : ℕ} (M_init : Mem w S) : DecisionTree w S → DecisionTree w S
  | .halt y => .halt y
  | .read a next => .read a (fun v => relabelTree M_init (next (swap0 (M_init a) v)))
  | .write a v next => .write a (swap0 (M_init a) v) (relabelTree M_init next)

theorem execTree_relabelTree {w S : ℕ} (M_init M : Mem w S) (t : DecisionTree w S) :
    relabelMem M_init (execTree M (relabelTree M_init t)).1 =
      (execTree (relabelMem M_init M) t).1 ∧
    (execTree M (relabelTree M_init t)).2 =
      (execTree (relabelMem M_init M) t).2 := by
  induction t generalizing M with
  | halt y => exact ⟨rfl, rfl⟩
  | read a next ih =>
      obtain ⟨h1, h2⟩ := ih (swap0 (M_init a) (M a)) M
      refine ⟨h1, ?_⟩
      dsimp only [relabelTree, execTree, relabelMem] at h2 ⊢
      rw [congrArg Prod.fst h2, congrArg Prod.snd h2]
  | write a v next ih =>
      obtain ⟨h1, h2⟩ := ih (updateMem M a (swap0 (M_init a) v))
      rw [relabelMem_updateMem] at h1 h2
      refine ⟨h1, ?_⟩
      dsimp only [relabelTree, execTree] at h2 ⊢
      rw [congrArg Prod.fst h2, congrArg Prod.snd h2]

/-- Relabel a membership structure so running from `zeroMem` matches running `D` from `M_init`. -/
def relabelStructure {w S : ℕ} (M_init : Mem w S) (D : MembershipStructure w S) :
    MembershipStructure w S where
  tree := fun σ => relabelTree M_init (D.tree σ)

theorem execSeqFrom_relabelStructure {w S : ℕ} (M_init : Mem w S)
    (D : MembershipStructure w S) (M : Mem w S) (X : Finset (Fin (2 ^ w))) (seq : List (Op w)) :
    relabelMem M_init (execSeqFrom (relabelStructure M_init D) M X seq).1 =
      (execSeqFrom D (relabelMem M_init M) X seq).1 ∧
    (execSeqFrom (relabelStructure M_init D) M X seq).2 =
      (execSeqFrom D (relabelMem M_init M) X seq).2 := by
  induction seq generalizing M X with
  | nil => exact ⟨rfl, rfl⟩
  | cons σ rest ih =>
      have ht := execTree_relabelTree M_init M (D.tree σ)
      obtain ⟨h1, h2⟩ := ih (execTree M (relabelTree M_init (D.tree σ))).1 (applyOp X σ)
      rw [ht.1] at h1 h2
      refine ⟨h1, ?_⟩
      change (_, _, _) = (_, _, _)
      have htree : (relabelStructure M_init D).tree σ = relabelTree M_init (D.tree σ) := rfl
      have hout : (execTree M (relabelTree M_init (D.tree σ))).2.1 =
          (execTree (relabelMem M_init M) (D.tree σ)).2.1 := congrArg Prod.fst ht.2
      have hpr : (execTree M (relabelTree M_init (D.tree σ))).2.2 =
          (execTree (relabelMem M_init M) (D.tree σ)).2.2 := congrArg Prod.snd ht.2
      simp only [htree]
      rw [hout, hpr, congrArg Prod.fst h2, congrArg (fun p => p.2.1) h2,
        congrArg (fun p => p.2.2) h2]

theorem execSeqFrom_relabelStructure_zero {w S : ℕ} (M_init : Mem w S)
    (D : MembershipStructure w S) (X : Finset (Fin (2 ^ w))) (seq : List (Op w)) :
    (execSeqFrom (relabelStructure M_init D) (zeroMem w S) X seq).2 =
      (execSeqFrom D M_init X seq).2 := by
  have h := (execSeqFrom_relabelStructure M_init D (zeroMem w S) X seq).2
  rwa [relabelMem_zeroMem] at h

/-! ## 3. Theorem 1(a)–(b): General Space- and Error-Aware Trade-off (No `C ≤ β`) -/

/-- **Theorem 1(a) (Worst-case lookups, general space `S = C * N`, `δ`-AMQ):**
Requires **no upper bound `C ≤ β`**. -/
theorem theorem1a_delta_amq_worst_case_query
    (N w C d β : ℕ) (δ tu : ℝ)
    (hN : 16 ≤ N)
    (hw : Nat.ceil (Real.logb 2 (N : ℝ)) + 2 ≤ w)
    (hC : 1 ≤ C)
    (hd : 1 ≤ d)
    (hδ : 0 ≤ δ)
    (hβ1 : 1000000 ≤ β)
    (hβw : w ≤ β)
    (hβN : β ^ depthExp d ≤ N)
    (hβU : (N : ℝ) * (C : ℝ) ^ d * (1 + δ * (2 : ℝ) ^ w / (N : ℝ)) *
      (β : ℝ) ^ depthExp d ≤ (2 : ℝ) ^ w)
    (htu0 : 0 ≤ tu)
    (htu : tu ≤ (β : ℝ) / (1000000 * (21 : ℝ) ^ d) - 2 * (d : ℝ) - 1)
    (D : MembershipStructure w (C * N)) :
    ∃ seq : List (Op w),
      IsValidSeq N w seq ∧
      IsTrailingLookupSeq seq ∧
      seq.length = N ∧
      ¬ CorrectlyExecutesDeltaAMQWorstCaseQuery D δ seq tu d := by
  by_contra hAll
  push Not at hAll
  obtain ⟨M₀, step, hM₀, hPlay⟩ := worst_case_query_amq_reduction N d hN hd δ tu htu0 D hAll
  let T' : ℕ := Nat.ceil tu + 2 * d
  have hT' : 1 ≤ T' := by dsimp [T']; omega
  have hβT : 1000000 * 21 ^ d * T' ≤ β := by
    have hden_pos : (0 : ℝ) < 1000000 * (21 : ℝ) ^ d := by positivity
    have hceil : (Nat.ceil tu : ℝ) < tu + 1 := Nat.ceil_lt_add_one htu0
    have hT'_le : (T' : ℝ) ≤ (β : ℝ) / (1000000 * (21 : ℝ) ^ d) := by
      have : (T' : ℝ) = (Nat.ceil tu : ℝ) + 2 * (d : ℝ) := by dsimp [T']; push_cast; ring
      linarith
    have hmul : 1000000 * (21 : ℝ) ^ d * (T' : ℝ) ≤ (β : ℝ) := by
      have h1 := (le_div_iff₀ hden_pos).mp hT'_le
      linarith
    exact_mod_cast hmul
  have hΛ₀ : (1 : ℝ) ≤ 1 + δ * (2 : ℝ) ^ w / (N : ℝ) := by
    have : (0 : ℝ) ≤ δ * (2 : ℝ) ^ w / (N : ℝ) := by positivity
    linarith
  have hN'lo : (N : ℝ) / (β : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by
    have hβ_pos : (0 : ℝ) < (β : ℝ) := by positivity
    rw [div_le_iff₀ hβ_pos]
    have hnat : N ≤ (N - 1) * β :=
      le_trans (show N ≤ (N - 1) * 2 by omega) (Nat.mul_le_mul_left _ (by omega))
    exact_mod_cast hnat
  exact contradiction_of_clean_amq_player hN hw hC hT' hβ1 hβw hβT hΛ₀ hβN hβU
    (by omega) hN'lo (Nat.sub_le N 1)
    (fun x => extractROTree d (D.tree (.lookup x)))
    (fun x => extractROTree_depth_le d (D.tree (.lookup x)))
    M₀ step hM₀ hPlay

/-- **Theorem 1(b) (Amortized lookups, general space `S = C * N`, `δ`-AMQ):**
Requires **no upper bound `C ≤ β`**. -/
theorem theorem1b_delta_amq_amortized_query
    (N w C β : ℕ) (δ tq tu : ℝ)
    (hN : 16 ≤ N)
    (hw : Nat.ceil (Real.logb 2 (N : ℝ)) + 2 ≤ w)
    (hC : 1 ≤ C)
    (hδ : 0 ≤ δ)
    (htq0 : 0 ≤ tq)
    (hβ1 : 1000000 ≤ β)
    (hβw : w ≤ β)
    (hβN : β ^ depthExp (Nat.floor (2 * tq) + 1) ≤ N)
    (hβU : (N : ℝ) * (C : ℝ) ^ (Nat.floor (2 * tq) + 1) *
      (1 + δ * (2 : ℝ) ^ w / (N : ℝ)) *
      (β : ℝ) ^ depthExp (Nat.floor (2 * tq) + 1) ≤ (2 : ℝ) ^ w)
    (htu0 : 0 ≤ tu)
    (htu : tu ≤ (β : ℝ) /
      (10000000 * ((Nat.floor (2 * tq) + 2 : ℕ) : ℝ) *
        (21 : ℝ) ^ (Nat.floor (2 * tq) + 1)) - 2)
    (D : MembershipStructure w (C * N)) :
    ∃ seq : List (Op w),
      IsValidSeq N w seq ∧
      IsDeleteFreeDistinct seq ∧
      N ≤ seq.length ∧ seq.length ≤ 2 * N ∧
      ¬ CorrectlyExecutesDeltaAMQAsymmetric D δ seq tu tq := by
  by_contra hAll
  push Not at hAll
  set d : ℕ := Nat.floor (2 * tq) + 1 with hd_def
  have hd : 1 ≤ d := by omega
  let qu : ℕ := Nat.ceil tu + 1
  have hqu1 : 1 ≤ qu := by dsimp [qu]; omega
  let N' : ℕ := (N - 1) / qu
  let T' : ℕ := 2 * (d + 1) * qu
  have hT' : 1 ≤ T' := by dsimp [T']; nlinarith
  have hqu_β : 10000000 * (d + 1) * 21 ^ d * qu ≤ β := by
    have hden_pos : (0 : ℝ) < 10000000 * ((d + 1 : ℕ) : ℝ) * (21 : ℝ) ^ d := by positivity
    have hceil : (Nat.ceil tu : ℝ) < tu + 1 := Nat.ceil_lt_add_one htu0
    have hqu_le : (qu : ℝ) ≤ (β : ℝ) / (10000000 * ((d + 1 : ℕ) : ℝ) * (21 : ℝ) ^ d) := by
      have hcast_qu : (qu : ℝ) = (Nat.ceil tu : ℝ) + 1 := by dsimp [qu]; push_cast; ring
      have hd1 : Nat.floor (2 * tq) + 2 = d + 1 := by omega
      rw [hd1] at htu
      linarith
    have hmul : 10000000 * ((d + 1 : ℕ) : ℝ) * (21 : ℝ) ^ d * (qu : ℝ) ≤ (β : ℝ) := by
      have h1 := (le_div_iff₀ hden_pos).mp hqu_le
      linarith
    exact_mod_cast hmul
  have hβT : 1000000 * 21 ^ d * T' ≤ β := by
    have hle : 1000000 * 21 ^ d * T' ≤ 10000000 * (d + 1) * 21 ^ d * qu := by
      dsimp [T']
      have : 1000000 * 21 ^ d * (2 * (d + 1) * qu) = 2000000 * (d + 1) * 21 ^ d * qu := by ring
      rw [this]
      exact Nat.mul_le_mul_right _
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num)))
    exact le_trans hle hqu_β
  have h4qu_β : 4 * qu ≤ β := by
    have h21 : 1 ≤ 21 ^ d := Nat.one_le_pow _ _ (by omega)
    have hfac : 4 ≤ 10000000 * (d + 1) * 21 ^ d := by nlinarith
    exact le_trans (Nat.mul_le_mul_right qu hfac) hqu_β
  have hβ_le_N : β ≤ N := by
    have hE : 1 ≤ depthExp d := le_trans (by omega) (depthExp_pos d)
    calc β = β ^ 1 := (pow_one β).symm
      _ ≤ β ^ depthExp d := Nat.pow_le_pow_right (by omega) hE
      _ ≤ N := hβN
  have hN'pos : 1 ≤ N' := Nat.div_pos (by omega) (by omega)
  have hN'hi : N' ≤ N - 1 := Nat.div_le_self (N - 1) qu
  have hN_le_two_qu_N' : N ≤ 2 * qu * N' := by
    have hdiv := Nat.div_add_mod (N - 1) qu
    have hmod : (N - 1) % qu < qu := Nat.mod_lt (N - 1) (by omega)
    change qu * N' + (N - 1) % qu = N - 1 at hdiv
    have hqu_le : qu ≤ qu * N' := Nat.le_mul_of_pos_right qu hN'pos
    have h2eq : 2 * qu * N' = qu * N' + qu * N' := by ring
    omega
  have hN'lo : (N : ℝ) / (β : ℝ) ≤ (N' : ℝ) := by
    have hβ_pos : (0 : ℝ) < (β : ℝ) := by positivity
    rw [div_le_iff₀ hβ_pos]
    have hnat : N ≤ N' * β := by nlinarith
    exact_mod_cast hnat
  have htu_lt_qu : tu < (qu : ℝ) := by
    have hle : tu ≤ (Nat.ceil tu : ℝ) := Nat.le_ceil tu
    have hcast : (qu : ℝ) = (Nat.ceil tu : ℝ) + 1 := by dsimp [qu]; push_cast; ring
    linarith
  have h2tq_lt_d : 2 * tq < (d : ℝ) := by
    have hlt := Nat.lt_floor_add_one (2 * tq)
    have hcast : (d : ℝ) = (Nat.floor (2 * tq) : ℝ) + 1 := by rw [hd_def]; push_cast; ring
    linarith
  have hSlow : tu * (N' : ℝ) + tq * (N : ℝ) < ((d + 1 : ℕ) : ℝ) * (N : ℝ) := by
    have hquN'_lt : (qu : ℝ) * (N' : ℝ) < (N : ℝ) := by
      have hnat : qu * N' < N := lt_of_le_of_lt (Nat.mul_div_le (N - 1) qu) (by omega)
      exact_mod_cast hnat
    have h1 : tu * (N' : ℝ) ≤ (qu : ℝ) * (N' : ℝ) :=
      mul_le_mul_of_nonneg_right htu_lt_qu.le (Nat.cast_nonneg N')
    have h2 : tq * (N : ℝ) ≤ (d : ℝ) * (N : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg N)
    push_cast
    linarith
  have hCost : ∀ mu mq : ℕ, mu ≤ N' → mu + mq ≤ 2 * N - 2 →
      tu * (mu : ℝ) + tq * (mq : ℝ) ≤ (T' : ℝ) * (N' : ℝ) := by
    intro mu mq hmu hsum
    have h1 : tu * (mu : ℝ) ≤ (qu : ℝ) * (N' : ℝ) :=
      mul_le_mul htu_lt_qu.le (by exact_mod_cast hmu) (Nat.cast_nonneg mu) (Nat.cast_nonneg qu)
    have hmq_le : (mq : ℝ) ≤ 2 * (N : ℝ) := by
      exact_mod_cast (show mq ≤ 2 * N by omega)
    have h2 : tq * (mq : ℝ) ≤ (d : ℝ) * (N : ℝ) := by
      calc tq * (mq : ℝ) ≤ tq * (2 * (N : ℝ)) := mul_le_mul_of_nonneg_left hmq_le htq0
        _ = (2 * tq) * (N : ℝ) := by ring
        _ ≤ (d : ℝ) * (N : ℝ) := mul_le_mul_of_nonneg_right h2tq_lt_d.le (Nat.cast_nonneg N)
    have hN_real : (N : ℝ) ≤ 2 * (qu : ℝ) * (N' : ℝ) := by exact_mod_cast hN_le_two_qu_N'
    have h3 : (d : ℝ) * (N : ℝ) ≤ 2 * (d : ℝ) * (qu : ℝ) * (N' : ℝ) := by
      calc (d : ℝ) * (N : ℝ) ≤ (d : ℝ) * (2 * (qu : ℝ) * (N' : ℝ)) :=
            mul_le_mul_of_nonneg_left hN_real (Nat.cast_nonneg d)
        _ = 2 * (d : ℝ) * (qu : ℝ) * (N' : ℝ) := by ring
    have hquN'_nonneg : (0 : ℝ) ≤ (qu : ℝ) * (N' : ℝ) := by positivity
    have hT'cast : (T' : ℝ) * (N' : ℝ) = 2 * ((d : ℝ) + 1) * (qu : ℝ) * (N' : ℝ) := by
      dsimp [T']; push_cast; ring
    linarith
  have hΛ₀ : (1 : ℝ) ≤ 1 + δ * (2 : ℝ) ^ w / (N : ℝ) := by
    have : (0 : ℝ) ≤ δ * (2 : ℝ) ^ w / (N : ℝ) := by positivity
    linarith
  obtain ⟨M₀, step, hM₀, hPlay⟩ :=
    amortized_clean_amq_reduction N d N' hN hd hN'pos hN'hi δ tu tq htu0 htq0 hSlow T' hCost D hAll
  exact contradiction_of_clean_amq_player hN hw hC hT' hβ1 hβw hβT hΛ₀ hβN hβU
    hN'pos hN'lo (by omega)
    (fun x => extractROTree d (D.tree (.lookup x)))
    (fun x => extractROTree_depth_le d (D.tree (.lookup x)))
    M₀ step hM₀ hPlay

/-! ## 4. Analytic & Space-Padding Helpers -/

private lemma numInserts_add_numLookups_of_df {w : ℕ}
    (X : Finset (Fin (2 ^ w))) (seq : List (Op w))
    (hdf : IsDeleteFreeDistinctFrom X seq) :
    numInserts seq + numLookups seq = seq.length := by
  induction seq generalizing X with
  | nil => rfl
  | cons σ rest ih =>
      cases σ with
      | lookup x =>
          have h := ih X hdf
          simp only [numInserts, numLookups, List.countP_cons, List.length_cons,
            Bool.false_eq_true, ↓reduceIte] at h ⊢
          omega
      | insert x =>
          have h := ih (insert x X) hdf.2
          simp only [numInserts, numLookups, List.countP_cons, List.length_cons,
            Bool.false_eq_true, ↓reduceIte] at h ⊢
          omega
      | delete x => exact False.elim hdf

private lemma space_factor_bound {S N : ℕ} {c : ℝ}
    (hN : 1 ≤ N) (hc : 1 ≤ c) (hS : (S : ℝ) ≤ (N : ℝ) ^ c) :
    1 ≤ S / N + 1 ∧ S ≤ (S / N + 1) * N ∧ ((S / N + 1 : ℕ) : ℝ) ≤ 2 * (N : ℝ) ^ (c - 1) := by
  refine ⟨Nat.le_add_left 1 (S / N), ?_, ?_⟩
  · have hlt := Nat.lt_mul_div_succ S (by omega : 0 < N)
    rw [mul_comm] at hlt
    exact Nat.le_of_lt hlt
  · have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hdiv : ((S / N : ℕ) : ℝ) ≤ (S : ℝ) / (N : ℝ) := Nat.cast_div_le
    have hpow : (S : ℝ) / (N : ℝ) ≤ (N : ℝ) ^ (c - 1) := by
      rw [Real.rpow_sub_one hNpos.ne']
      exact div_le_div_of_nonneg_right hS hNpos.le
    have hone : (1 : ℝ) ≤ (N : ℝ) ^ (c - 1) :=
      Real.one_le_rpow (by exact_mod_cast hN) (by linarith)
    push_cast
    linarith

private lemma ceil_logb_add_two_le_of_log_bound {N w : ℕ}
    (hN : 16 ≤ N) (h : Real.logb 2 (N : ℝ) + 3 ≤ (w : ℝ)) :
    Nat.ceil (Real.logb 2 (N : ℝ)) + 2 ≤ w := by
  have hlog0 : 0 ≤ Real.logb 2 (N : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ N by omega))
  have hceil : (Nat.ceil (Real.logb 2 (N : ℝ)) : ℝ) < Real.logb 2 (N : ℝ) + 1 :=
    Nat.ceil_lt_add_one hlog0
  have hreal : ((Nat.ceil (Real.logb 2 (N : ℝ)) + 2 : ℕ) : ℝ) ≤ (w : ℝ) := by
    push_cast; linarith
  exact_mod_cast hreal

private lemma tendsto_rpow_atTop_nat {α : ℝ} (hα : 0 < α) :
    Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ α) Filter.atTop Filter.atTop :=
  (tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop

private lemma tendsto_logb_atTop_nat :
    Filter.Tendsto (fun N : ℕ => Real.logb 2 (N : ℝ)) Filter.atTop Filter.atTop := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  simpa [Real.logb] using h1.atTop_div_const hlog2

private lemma tendsto_logb_div_rpow_zero {α : ℝ} (hα : 0 < α) :
    Filter.Tendsto (fun N : ℕ => Real.logb 2 (N : ℝ) / (N : ℝ) ^ α) Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun x : ℝ => Real.log x / x ^ α) Filter.atTop (nhds 0) :=
    (isLittleO_log_rpow_atTop hα).tendsto_div_nhds_zero
  have h2 : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ) / (N : ℝ) ^ α) Filter.atTop (nhds 0) :=
    h1.comp tendsto_natCast_atTop_atTop
  have h3 := h2.div_const (Real.log 2)
  simpa [Real.logb, div_div, mul_comm, zero_div] using h3

private lemma logb_two_pow_nat (k : ℕ) : Real.logb 2 ((2 : ℝ) ^ k) = (k : ℝ) := by
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]

private lemma d_mul_21_pow_le_128_pow (d : ℕ) (hd : 1 ≤ d) :
    (d + 1) * (d + 2) * 21 ^ d ≤ 128 ^ d := by
  induction d with
  | zero => omega
  | succ k ih =>
      cases k with
      | zero => norm_num
      | succ m =>
          have ih' := ih (by omega)
          have hstep : (m + 3) * (m + 4) * 21 ≤ 128 * ((m + 2) * (m + 3)) := by
            have h1 : (m + 4) * 21 ≤ 128 * (m + 2) := by omega
            calc (m + 3) * (m + 4) * 21 = (m + 3) * ((m + 4) * 21) := by ring
              _ ≤ (m + 3) * (128 * (m + 2)) := Nat.mul_le_mul_left (m + 3) h1
              _ = 128 * ((m + 2) * (m + 3)) := by ring
          calc (m + 1 + 1 + 1) * (m + 1 + 1 + 2) * 21 ^ (m + 1 + 1)
              = ((m + 3) * (m + 4) * 21) * 21 ^ (m + 1) := by rw [pow_succ]; ring
            _ ≤ (128 * ((m + 2) * (m + 3))) * 21 ^ (m + 1) :=
                  Nat.mul_le_mul_right _ hstep
            _ = 128 * ((m + 2) * (m + 3) * 21 ^ (m + 1)) := by ring
            _ ≤ 128 * 128 ^ (m + 1) := Nat.mul_le_mul_left 128 ih'
            _ = 128 ^ (m + 1 + 1) := by ring

private lemma eventually_mul_logb_pow_seven_le_self (M : ℝ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ t : ℝ, B ≤ t → M * (Real.logb 2 t) ^ 7 ≤ t := by
  let M' : ℝ := max M 1
  have hM' : 1 ≤ M' := le_max_right M 1
  let c : ℝ := M' * (32 : ℝ) ^ 7
  have hc : 0 ≤ c := by positivity
  refine ⟨max 1 (c ^ 2), le_max_left _ _, fun t ht => ?_⟩
  have ht1 : 1 ≤ t := le_trans (le_max_left _ _) ht
  have htc : c ^ 2 ≤ t := le_trans (le_max_right _ _) ht
  have ht0 : 0 ≤ t := by linarith
  let t₁ : ℝ := Real.sqrt t
  let t₂ : ℝ := Real.sqrt t₁
  let t₃ : ℝ := Real.sqrt t₂
  let t₄ : ℝ := Real.sqrt t₃
  have ht₁_ge : 1 ≤ t₁ := by simpa [t₁] using Real.sqrt_le_sqrt ht1
  have ht₂_ge : 1 ≤ t₂ := by simpa [t₂] using Real.sqrt_le_sqrt ht₁_ge
  have ht₃_ge : 1 ≤ t₃ := by simpa [t₃] using Real.sqrt_le_sqrt ht₂_ge
  have ht₄_ge : 1 ≤ t₄ := by simpa [t₄] using Real.sqrt_le_sqrt ht₃_ge
  have hsq1 : t₁ ^ 2 = t := Real.sq_sqrt ht0
  have hsq2 : t₂ ^ 2 = t₁ := Real.sq_sqrt (by linarith)
  have hsq3 : t₃ ^ 2 = t₂ := Real.sq_sqrt (by linarith)
  have hsq4 : t₄ ^ 2 = t₃ := Real.sq_sqrt (by linarith)
  have hpow8 : t₄ ^ 8 = t₁ := by
    calc t₄ ^ 8 = ((t₄ ^ 2) ^ 2) ^ 2 := by ring
      _ = (t₃ ^ 2) ^ 2 := by rw [hsq4]
      _ = t₂ ^ 2 := by rw [hsq3]
      _ = t₁ := hsq2
  have hpow16 : t₄ ^ 16 = t := by
    calc t₄ ^ 16 = (t₄ ^ 8) ^ 2 := by ring
      _ = t₁ ^ 2 := by rw [hpow8]
      _ = t := hsq1
  have hlog_le : Real.log t ≤ 16 * t₄ := by
    conv_lhs => rw [← hpow16]
    rw [Real.log_pow]
    push_cast
    linarith [Real.log_le_sub_one_of_pos (show 0 < t₄ by linarith)]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by linarith [four_thirds_lt_two_mul_log_two]
  have hlogb_nonneg : 0 ≤ Real.logb 2 t := Real.logb_nonneg (by norm_num) ht1
  have hlogb_le : Real.logb 2 t ≤ 32 * t₄ := by
    rw [Real.logb, div_le_iff₀ hlog2_pos]
    have hlog_nonneg : 0 ≤ Real.log t := Real.log_nonneg ht1
    nlinarith
  have hpow7_le : t₄ ^ 7 ≤ t₁ := by
    rw [← hpow8]
    exact pow_le_pow_right₀ ht₄_ge (by norm_num)
  have hlogb7 : (Real.logb 2 t) ^ 7 ≤ (32 : ℝ) ^ 7 * t₁ := by
    calc (Real.logb 2 t) ^ 7 ≤ (32 * t₄) ^ 7 := pow_le_pow_left₀ hlogb_nonneg hlogb_le 7
      _ = (32 : ℝ) ^ 7 * t₄ ^ 7 := by ring
      _ ≤ (32 : ℝ) ^ 7 * t₁ := mul_le_mul_of_nonneg_left hpow7_le (by positivity)
  have hc_le : c ≤ t₁ := by
    rw [← Real.sqrt_sq hc]
    exact Real.sqrt_le_sqrt htc
  calc M * (Real.logb 2 t) ^ 7
      ≤ M' * (Real.logb 2 t) ^ 7 :=
        mul_le_mul_of_nonneg_right (le_max_left M 1) (pow_nonneg hlogb_nonneg 7)
    _ ≤ M' * ((32 : ℝ) ^ 7 * t₁) := mul_le_mul_of_nonneg_left hlogb7 (by linarith)
    _ = c * t₁ := by dsimp [c]; ring
    _ ≤ t₁ * t₁ := mul_le_mul_of_nonneg_right hc_le (by linarith)
    _ = t := Real.mul_self_sqrt ht0

/-! ## 5. Theorem 3(b) & Corollary 2(a)–(b): Sharp `d`-Probe Thresholds -/

/-- **Theorem 3(b) (Sharp `d`-probe polynomial-space threshold, worst-case lookups):**
For any constant `c > 1`, `d ≥ 1`, `η > 0`, and `w(N) ≥ ((c - 1) * d + 1 + η) * log₂ N` with
`log₂(w(N)) / log₂ N → 0`, every deterministic structure in `S ≤ N^c` cells either errs, makes
`> d` probes on a lookup, or incurs amortized update cost exceeding
`N ^ (min 1 η / (4 * depthExp d))`. -/
theorem thm3b_poly_space_sharp_d_probe
    (c : ℝ) (hc : 1 < c) (d : ℕ) (hd : 1 ≤ d) (η : ℝ) (hη : 0 < η)
    (w : ℕ → ℕ)
    (hw_lo : ∀ᶠ N : ℕ in Filter.atTop,
      ((c - 1) * (d : ℝ) + 1 + η) * Real.logb 2 (N : ℝ) ≤ (w N : ℝ))
    (hw_sub : Filter.Tendsto
      (fun N : ℕ => Real.logb 2 (w N : ℝ) / Real.logb 2 (N : ℝ)) Filter.atTop (nhds 0)) :
    ∃ N₀ : ℕ, 16 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ∀ S : ℕ, (S : ℝ) ≤ (N : ℝ) ^ c →
        ∀ D : MembershipStructure (w N) S,
          ∃ seq : List (Op (w N)),
            IsValidSeq N (w N) seq ∧
            IsTrailingLookupSeq seq ∧
            seq.length = N ∧
            ¬ CorrectlyExecutesWorstCaseQuery D seq
              ((N : ℝ) ^ (min 1 η / (4 * (depthExp d : ℝ)))) d := by
  set μ : ℝ := min 1 η with hμ_def
  have hμ_pos : 0 < μ := lt_min zero_lt_one hη
  have hμ_le1 : μ ≤ 1 := min_le_left 1 η
  have hμ_leη : μ ≤ η := min_le_right 1 η
  have hE_pos : (0 : ℝ) < (depthExp d : ℝ) := by
    have := depthExp_pos d
    positivity
  set γ : ℝ := μ / (2 * (depthExp d : ℝ)) with hγ_def
  have hγ_pos : 0 < γ := by positivity
  have hγ2_pos : 0 < γ / 2 := by positivity
  have hη2_pos : 0 < η / 2 := by positivity
  -- Eventual inequalities for large `N`.
  have h1 : ∀ᶠ N : ℕ in Filter.atTop, (3 / η : ℝ) ≤ Real.logb 2 (N : ℝ) :=
    tendsto_logb_atTop_nat.eventually_ge_atTop (3 / η)
  have h2 : ∀ᶠ N : ℕ in Filter.atTop, Real.logb 2 (w N : ℝ) / Real.logb 2 (N : ℝ) ≤ γ / 2 :=
    (tendsto_order.mp hw_sub).2 (γ / 2) hγ2_pos |>.mono fun _ h => h.le
  have h3 : ∀ᶠ N : ℕ in Filter.atTop,
      (1000001 : ℝ) ≤ (N : ℝ) ^ γ :=
    (tendsto_rpow_atTop_nat hγ_pos).eventually_ge_atTop 1000001
  have h4 : ∀ᶠ N : ℕ in Filter.atTop,
      (2 : ℝ) ^ d ≤ (N : ℝ) ^ (η / 2) :=
    (tendsto_rpow_atTop_nat hη2_pos).eventually_ge_atTop ((2 : ℝ) ^ d)
  have h5 : ∀ᶠ N : ℕ in Filter.atTop,
      (1000000 * (21 : ℝ) ^ d) * (2 * (d : ℝ) + 2) + 1 ≤ (N : ℝ) ^ (γ / 2) :=
    (tendsto_rpow_atTop_nat hγ2_pos).eventually_ge_atTop _
  have hall : ∀ᶠ N : ℕ in Filter.atTop,
      16 ≤ N ∧
      ((c - 1) * (d : ℝ) + 1 + η) * Real.logb 2 (N : ℝ) ≤ (w N : ℝ) ∧
      (3 / η : ℝ) ≤ Real.logb 2 (N : ℝ) ∧
      Real.logb 2 (w N : ℝ) / Real.logb 2 (N : ℝ) ≤ γ / 2 ∧
      (1000001 : ℝ) ≤ (N : ℝ) ^ γ ∧
      (2 : ℝ) ^ d ≤ (N : ℝ) ^ (η / 2) ∧
      (1000000 * (21 : ℝ) ^ d) * (2 * (d : ℝ) + 2) + 1 ≤ (N : ℝ) ^ (γ / 2) := by
    filter_upwards [Filter.eventually_ge_atTop 16, hw_lo, h1, h2, h3, h4, h5]
      with N a b c1 d1 e1 f1 g1
    exact ⟨a, b, c1, d1, e1, f1, g1⟩
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp hall
  refine ⟨max 16 N₁, le_max_left _ _, fun N hNge S hS D => ?_⟩
  obtain ⟨hN, hwN, hlogN_ge, hsub, hNγ_big, h2d_le, hNγ2_big⟩ :=
    hN₁ N (le_trans (le_max_right _ _) hNge)
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hlogN_pos : 0 < Real.logb 2 (N : ℝ) := by
    have : (0 : ℝ) < 3 / η := by positivity
    linarith
  have hw_ceil : Nat.ceil (Real.logb 2 (N : ℝ)) + 2 ≤ w N := by
    apply ceil_logb_add_two_le_of_log_bound hN
    have hηlog : 3 ≤ η * Real.logb 2 (N : ℝ) := by
      have := (div_le_iff₀ hη).mp hlogN_ge
      linarith
    have hcd0 : 0 ≤ (c - 1) * (d : ℝ) * Real.logb 2 (N : ℝ) := by
      have : 0 ≤ c - 1 := by linarith
      positivity
    nlinarith
  let C : ℕ := S / N + 1
  obtain ⟨hC1, hSC, hC_le⟩ := space_factor_bound (show 1 ≤ N by omega) hc.le hS
  let β : ℕ := Nat.floor ((N : ℝ) ^ γ)
  have hβ_gt : (N : ℝ) ^ γ - 1 < (β : ℝ) := by
    linarith [Nat.lt_floor_add_one ((N : ℝ) ^ γ)]
  have hβ_le : (β : ℝ) ≤ (N : ℝ) ^ γ := Nat.floor_le (by positivity)
  have hβ1 : 1000000 ≤ β := by
    have : (1000000 : ℝ) ≤ (β : ℝ) := by linarith
    exact_mod_cast this
  have hNγ_split : (N : ℝ) ^ (γ / 2) * (N : ℝ) ^ (γ / 2) = (N : ℝ) ^ γ := by
    rw [← Real.rpow_add hNpos]; congr 1; ring
  have hNγ2_ge2 : (2 : ℝ) ≤ (N : ℝ) ^ (γ / 2) := by
    have hfac : (1 : ℝ) ≤ (1000000 * (21 : ℝ) ^ d) * (2 * (d : ℝ) + 2) := by
      have : (1 : ℝ) ≤ (21 : ℝ) ^ d := one_le_pow₀ (by norm_num)
      nlinarith
    linarith
  have hβw : w N ≤ β := by
    have hw_pos : (0 : ℝ) < (w N : ℝ) := by
      have : 2 ≤ w N := by omega
      exact_mod_cast (show 0 < w N by omega)
    have hlogw : Real.logb 2 (w N : ℝ) ≤ (γ / 2) * Real.logb 2 (N : ℝ) :=
      (div_le_iff₀ hlogN_pos).mp hsub
    have hr := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hlogw
    have hlhs : (2 : ℝ) ^ Real.logb 2 (w N : ℝ) = (w N : ℝ) :=
      Real.rpow_logb (by norm_num) (by norm_num) hw_pos
    have hrhs : (2 : ℝ) ^ ((γ / 2) * Real.logb 2 (N : ℝ)) = (N : ℝ) ^ (γ / 2) := by
      rw [mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_logb (by norm_num) (by norm_num) hNpos]
    rw [hlhs, hrhs] at hr
    have hle : (N : ℝ) ^ (γ / 2) ≤ (N : ℝ) ^ γ - 1 := by nlinarith
    have : (w N : ℝ) ≤ (β : ℝ) := by linarith
    exact_mod_cast this
  have hβ_pow_le : (β : ℝ) ^ depthExp d ≤ (N : ℝ) ^ (μ / 2) := by
    calc (β : ℝ) ^ depthExp d
        ≤ ((N : ℝ) ^ γ) ^ depthExp d := pow_le_pow_left₀ (Nat.cast_nonneg β) hβ_le _
      _ = (N : ℝ) ^ (γ * (depthExp d : ℝ)) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
      _ = (N : ℝ) ^ (μ / 2) := by
          congr 1; dsimp [γ]; field_simp [hE_pos.ne']
  have hβN : β ^ depthExp d ≤ N := by
    have h1 : (N : ℝ) ^ (μ / 2) ≤ (N : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    rw [Real.rpow_one] at h1
    have : ((β ^ depthExp d : ℕ) : ℝ) ≤ (N : ℝ) := by
      push_cast; exact le_trans hβ_pow_le h1
    exact_mod_cast this
  have hβU : (N : ℝ) * (C : ℝ) ^ d * (β : ℝ) ^ depthExp d ≤ (2 : ℝ) ^ (w N) := by
    have hCd : (C : ℝ) ^ d ≤ (2 : ℝ) ^ d * (N : ℝ) ^ ((c - 1) * (d : ℝ)) := by
      calc (C : ℝ) ^ d ≤ (2 * (N : ℝ) ^ (c - 1)) ^ d :=
              pow_le_pow_left₀ (Nat.cast_nonneg C) hC_le d
        _ = (2 : ℝ) ^ d * ((N : ℝ) ^ (c - 1)) ^ d := mul_pow _ _ _
        _ = (2 : ℝ) ^ d * (N : ℝ) ^ ((c - 1) * (d : ℝ)) := by
              rw [← Real.rpow_natCast ((N : ℝ) ^ (c - 1)), ← Real.rpow_mul hNpos.le]
    have hβ_η : (β : ℝ) ^ depthExp d ≤ (N : ℝ) ^ (η / 2) :=
      le_trans hβ_pow_le (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith))
    have h2w : (N : ℝ) ^ ((c - 1) * (d : ℝ) + 1 + η) ≤ (2 : ℝ) ^ (w N) := by
      have hr := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hwN
      have hlhs : (2 : ℝ) ^ (((c - 1) * (d : ℝ) + 1 + η) * Real.logb 2 (N : ℝ)) =
          (N : ℝ) ^ ((c - 1) * (d : ℝ) + 1 + η) := by
        rw [mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          Real.rpow_logb (by norm_num) (by norm_num) hNpos]
      rw [hlhs, Real.rpow_natCast] at hr
      exact hr
    calc (N : ℝ) * (C : ℝ) ^ d * (β : ℝ) ^ depthExp d
        ≤ (N : ℝ) * ((2 : ℝ) ^ d * (N : ℝ) ^ ((c - 1) * (d : ℝ))) * (N : ℝ) ^ (η / 2) := by
          gcongr
      _ ≤ (N : ℝ) * ((N : ℝ) ^ (η / 2) * (N : ℝ) ^ ((c - 1) * (d : ℝ))) * (N : ℝ) ^ (η / 2) := by
          gcongr
      _ = (N : ℝ) ^ (1 : ℝ) * ((N : ℝ) ^ (η / 2) * (N : ℝ) ^ ((c - 1) * (d : ℝ))) *
            (N : ℝ) ^ (η / 2) := by rw [Real.rpow_one]
      _ = (N : ℝ) ^ ((c - 1) * (d : ℝ) + 1 + η) := by
          rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos, ← Real.rpow_add hNpos]
          congr 1; ring
      _ ≤ (2 : ℝ) ^ (w N) := h2w
  have htu_bound : (N : ℝ) ^ (γ / 2) ≤ (β : ℝ) / (1000000 * (21 : ℝ) ^ d) - 2 * (d : ℝ) - 1 := by
    have hden_pos : (0 : ℝ) < 1000000 * (21 : ℝ) ^ d := by positivity
    rw [le_sub_iff_add_le, le_sub_iff_add_le, le_div_iff₀ hden_pos]
    have hsum_le : (N : ℝ) ^ (γ / 2) + 1 + 2 * (d : ℝ) ≤ (N : ℝ) ^ (γ / 2) * (2 * (d : ℝ) + 2) := by
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      have h21 : (2 : ℝ) * (2 * (d : ℝ) + 1) ≤ (N : ℝ) ^ (γ / 2) * (2 * (d : ℝ) + 1) :=
        mul_le_mul_of_nonneg_right hNγ2_ge2 (by positivity)
      linarith
    have hprod : ((N : ℝ) ^ (γ / 2) + 1 + 2 * (d : ℝ)) * (1000000 * (21 : ℝ) ^ d) ≤
        (N : ℝ) ^ (γ / 2) * ((1000000 * (21 : ℝ) ^ d) * (2 * (d : ℝ) + 2)) := by
      have hm := mul_le_mul_of_nonneg_right hsum_le hden_pos.le
      linarith
    have hprod2 : (N : ℝ) ^ (γ / 2) * ((1000000 * (21 : ℝ) ^ d) * (2 * (d : ℝ) + 2) + 1) ≤
        (N : ℝ) ^ (γ / 2) * (N : ℝ) ^ (γ / 2) :=
      mul_le_mul_of_nonneg_left hNγ2_big (by positivity)
    have hprod3 : (N : ℝ) ^ (γ / 2) * ((1000000 * (21 : ℝ) ^ d) * (2 * (d : ℝ) + 2)) + 1 ≤
        (N : ℝ) ^ γ := by
      rw [← hNγ_split]
      linarith
    linarith
  have hγ2_eq : γ / 2 = min 1 η / (4 * (depthExp d : ℝ)) := by
    dsimp [γ, μ]; ring
  rw [hγ2_eq] at htu_bound
  obtain ⟨seq, hval, htrail, hlen, hbad⟩ :=
    asymmetric_worst_case_query_thm N (w N) C d β hN hw_ceil hC1 hd hβ1 hβw hβN hβU
      ((N : ℝ) ^ (min 1 η / (4 * (depthExp d : ℝ)))) (by positivity) htu_bound
      (embedStructure hSC D)
  rw [correctlyExecutesWorstCaseQuery_embedStructure] at hbad
  exact ⟨seq, hval, htrail, hlen, hbad⟩

/-- **Theorem 3(b) (Sharp `d`-probe amortized threshold):**
Under the same word-length threshold `w(N) ≥ ((c - 1) * d + 1 + η) * log₂ N` with `d ≥ 2` and
`log₂(w(N)) / log₂ N → 0`, every deterministic structure in `S ≤ N^c` cells fails amortized
cost `(d - 1) / 2` on some delete-free distinct sequence of length `m ∈ [N, 2N]`. -/
theorem thm3b_poly_space_sharp_d_probe_amortized
    (c : ℝ) (hc : 1 < c) (d : ℕ) (hd : 2 ≤ d) (η : ℝ) (hη : 0 < η)
    (w : ℕ → ℕ)
    (hw_lo : ∀ᶠ N : ℕ in Filter.atTop,
      ((c - 1) * (d : ℝ) + 1 + η) * Real.logb 2 (N : ℝ) ≤ (w N : ℝ))
    (hw_sub : Filter.Tendsto
      (fun N : ℕ => Real.logb 2 (w N : ℝ) / Real.logb 2 (N : ℝ)) Filter.atTop (nhds 0)) :
    ∃ N₀ : ℕ, 16 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ∀ S : ℕ, (S : ℝ) ≤ (N : ℝ) ^ c →
        ∀ D : MembershipStructure (w N) S,
          ∃ seq : List (Op (w N)),
            IsValidSeq N (w N) seq ∧
            IsDeleteFreeDistinct seq ∧
            N ≤ seq.length ∧ seq.length ≤ 2 * N ∧
            ¬ CorrectlyExecutesWithinAmortized D seq (((d - 1 : ℕ) : ℝ) / 2) := by
  set μ : ℝ := min 1 η with hμ_def
  have hμ_pos : 0 < μ := lt_min zero_lt_one hη
  have hE_pos : (0 : ℝ) < (depthExp d : ℝ) := by
    have := depthExp_pos d
    positivity
  set γ : ℝ := μ / (2 * (depthExp d : ℝ)) with hγ_def
  have hγ_pos : 0 < γ := by positivity
  have hγ2_pos : 0 < γ / 2 := by positivity
  have hη2_pos : 0 < η / 2 := by positivity
  let thresh : ℝ :=
    10000000 * ((d + 1 : ℕ) : ℝ) * (21 : ℝ) ^ d * ((((d - 1 : ℕ) : ℝ) / 2) + 2) + 1
  have h1 : ∀ᶠ N : ℕ in Filter.atTop, (3 / η : ℝ) ≤ Real.logb 2 (N : ℝ) :=
    tendsto_logb_atTop_nat.eventually_ge_atTop (3 / η)
  have h2 : ∀ᶠ N : ℕ in Filter.atTop, Real.logb 2 (w N : ℝ) / Real.logb 2 (N : ℝ) ≤ γ / 2 :=
    (tendsto_order.mp hw_sub).2 (γ / 2) hγ2_pos |>.mono fun _ h => h.le
  have h3 : ∀ᶠ N : ℕ in Filter.atTop, max 1000001 thresh ≤ (N : ℝ) ^ γ :=
    (tendsto_rpow_atTop_nat hγ_pos).eventually_ge_atTop _
  have h4 : ∀ᶠ N : ℕ in Filter.atTop, (2 : ℝ) ^ d ≤ (N : ℝ) ^ (η / 2) :=
    (tendsto_rpow_atTop_nat hη2_pos).eventually_ge_atTop ((2 : ℝ) ^ d)
  have h5 : ∀ᶠ N : ℕ in Filter.atTop, (2 : ℝ) ≤ (N : ℝ) ^ (γ / 2) :=
    (tendsto_rpow_atTop_nat hγ2_pos).eventually_ge_atTop 2
  have hall : ∀ᶠ N : ℕ in Filter.atTop,
      16 ≤ N ∧
      ((c - 1) * (d : ℝ) + 1 + η) * Real.logb 2 (N : ℝ) ≤ (w N : ℝ) ∧
      (3 / η : ℝ) ≤ Real.logb 2 (N : ℝ) ∧
      Real.logb 2 (w N : ℝ) / Real.logb 2 (N : ℝ) ≤ γ / 2 ∧
      max 1000001 thresh ≤ (N : ℝ) ^ γ ∧
      (2 : ℝ) ^ d ≤ (N : ℝ) ^ (η / 2) ∧
      (2 : ℝ) ≤ (N : ℝ) ^ (γ / 2) := by
    filter_upwards [Filter.eventually_ge_atTop 16, hw_lo, h1, h2, h3, h4, h5]
      with N a b c1 d1 e1 f1 g1
    exact ⟨a, b, c1, d1, e1, f1, g1⟩
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp hall
  refine ⟨max 16 N₁, le_max_left _ _, fun N hNge S hS D => ?_⟩
  obtain ⟨hN, hwN, hlogN_ge, hsub, hNγ_big, h2d_le, hNγ2_ge2⟩ :=
    hN₁ N (le_trans (le_max_right _ _) hNge)
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hlogN_pos : 0 < Real.logb 2 (N : ℝ) := by
    have : (0 : ℝ) < 3 / η := by positivity
    linarith
  have hw_ceil : Nat.ceil (Real.logb 2 (N : ℝ)) + 2 ≤ w N := by
    apply ceil_logb_add_two_le_of_log_bound hN
    have hηlog : 3 ≤ η * Real.logb 2 (N : ℝ) := by
      have := (div_le_iff₀ hη).mp hlogN_ge
      linarith
    have hcd0 : 0 ≤ (c - 1) * (d : ℝ) * Real.logb 2 (N : ℝ) := by
      have : 0 ≤ c - 1 := by linarith
      positivity
    nlinarith
  let C : ℕ := S / N + 1
  obtain ⟨hC1, hSC, hC_le⟩ := space_factor_bound (show 1 ≤ N by omega) hc.le hS
  let β : ℕ := Nat.floor ((N : ℝ) ^ γ)
  have hβ_gt : (N : ℝ) ^ γ - 1 < (β : ℝ) := by
    linarith [Nat.lt_floor_add_one ((N : ℝ) ^ γ)]
  have hβ_le : (β : ℝ) ≤ (N : ℝ) ^ γ := Nat.floor_le (by positivity)
  have hβ1 : 1000000 ≤ β := by
    have : (1000001 : ℝ) ≤ (N : ℝ) ^ γ := le_trans (le_max_left _ _) hNγ_big
    have : (1000000 : ℝ) ≤ (β : ℝ) := by linarith
    exact_mod_cast this
  have hNγ_split : (N : ℝ) ^ (γ / 2) * (N : ℝ) ^ (γ / 2) = (N : ℝ) ^ γ := by
    rw [← Real.rpow_add hNpos]; congr 1; ring
  have hβw : w N ≤ β := by
    have hw_pos : (0 : ℝ) < (w N : ℝ) := by
      have : 2 ≤ w N := by omega
      exact_mod_cast (show 0 < w N by omega)
    have hlogw : Real.logb 2 (w N : ℝ) ≤ (γ / 2) * Real.logb 2 (N : ℝ) :=
      (div_le_iff₀ hlogN_pos).mp hsub
    have hr := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hlogw
    have hlhs : (2 : ℝ) ^ Real.logb 2 (w N : ℝ) = (w N : ℝ) :=
      Real.rpow_logb (by norm_num) (by norm_num) hw_pos
    have hrhs : (2 : ℝ) ^ ((γ / 2) * Real.logb 2 (N : ℝ)) = (N : ℝ) ^ (γ / 2) := by
      rw [mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_logb (by norm_num) (by norm_num) hNpos]
    rw [hlhs, hrhs] at hr
    have hle : (N : ℝ) ^ (γ / 2) ≤ (N : ℝ) ^ γ - 1 := by nlinarith
    have : (w N : ℝ) ≤ (β : ℝ) := by linarith
    exact_mod_cast this
  have hβ_pow_le : (β : ℝ) ^ depthExp d ≤ (N : ℝ) ^ (μ / 2) := by
    calc (β : ℝ) ^ depthExp d
        ≤ ((N : ℝ) ^ γ) ^ depthExp d := pow_le_pow_left₀ (Nat.cast_nonneg β) hβ_le _
      _ = (N : ℝ) ^ (γ * (depthExp d : ℝ)) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
      _ = (N : ℝ) ^ (μ / 2) := by congr 1; dsimp [γ]; field_simp [hE_pos.ne']
  have hβN : β ^ depthExp d ≤ N := by
    have h1 : (N : ℝ) ^ (μ / 2) ≤ (N : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by linarith [min_le_left 1 η])
    rw [Real.rpow_one] at h1
    have : ((β ^ depthExp d : ℕ) : ℝ) ≤ (N : ℝ) := by
      push_cast; exact le_trans hβ_pow_le h1
    exact_mod_cast this
  have hβU : (N : ℝ) * (C : ℝ) ^ d * (β : ℝ) ^ depthExp d ≤ (2 : ℝ) ^ (w N) := by
    have hCd : (C : ℝ) ^ d ≤ (2 : ℝ) ^ d * (N : ℝ) ^ ((c - 1) * (d : ℝ)) := by
      calc (C : ℝ) ^ d ≤ (2 * (N : ℝ) ^ (c - 1)) ^ d :=
              pow_le_pow_left₀ (Nat.cast_nonneg C) hC_le d
        _ = (2 : ℝ) ^ d * ((N : ℝ) ^ (c - 1)) ^ d := mul_pow _ _ _
        _ = (2 : ℝ) ^ d * (N : ℝ) ^ ((c - 1) * (d : ℝ)) := by
              rw [← Real.rpow_natCast ((N : ℝ) ^ (c - 1)), ← Real.rpow_mul hNpos.le]
    have hβ_η : (β : ℝ) ^ depthExp d ≤ (N : ℝ) ^ (η / 2) :=
      le_trans hβ_pow_le (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith [min_le_right 1 η]))
    have h2w : (N : ℝ) ^ ((c - 1) * (d : ℝ) + 1 + η) ≤ (2 : ℝ) ^ (w N) := by
      have hr := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hwN
      have hlhs : (2 : ℝ) ^ (((c - 1) * (d : ℝ) + 1 + η) * Real.logb 2 (N : ℝ)) =
          (N : ℝ) ^ ((c - 1) * (d : ℝ) + 1 + η) := by
        rw [mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          Real.rpow_logb (by norm_num) (by norm_num) hNpos]
      rw [hlhs, Real.rpow_natCast] at hr
      exact hr
    calc (N : ℝ) * (C : ℝ) ^ d * (β : ℝ) ^ depthExp d
        ≤ (N : ℝ) * ((2 : ℝ) ^ d * (N : ℝ) ^ ((c - 1) * (d : ℝ))) * (N : ℝ) ^ (η / 2) := by
          gcongr
      _ ≤ (N : ℝ) * ((N : ℝ) ^ (η / 2) * (N : ℝ) ^ ((c - 1) * (d : ℝ))) * (N : ℝ) ^ (η / 2) := by
          gcongr
      _ = (N : ℝ) ^ (1 : ℝ) * ((N : ℝ) ^ (η / 2) * (N : ℝ) ^ ((c - 1) * (d : ℝ))) *
            (N : ℝ) ^ (η / 2) := by rw [Real.rpow_one]
      _ = (N : ℝ) ^ ((c - 1) * (d : ℝ) + 1 + η) := by
          rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos, ← Real.rpow_add hNpos]
          congr 1; ring
      _ ≤ (2 : ℝ) ^ (w N) := h2w
  let t : ℝ := ((d - 1 : ℕ) : ℝ) / 2
  have ht0 : 0 ≤ t := by positivity
  have hfl : Nat.floor (2 * t) + 1 = d := by
    have h2t : 2 * t = ((d - 1 : ℕ) : ℝ) := by dsimp [t]; ring
    rw [h2t, Nat.floor_natCast]
    omega
  have htu : t ≤ (β : ℝ) / (10000000 * ((Nat.floor (2 * t) + 2 : ℕ) : ℝ) *
      (21 : ℝ) ^ (Nat.floor (2 * t) + 1)) - 2 := by
    have hfl2 : Nat.floor (2 * t) + 2 = d + 1 := by omega
    rw [hfl, hfl2]
    have hden_pos : (0 : ℝ) < 10000000 * ((d + 1 : ℕ) : ℝ) * (21 : ℝ) ^ d := by positivity
    rw [le_sub_iff_add_le, le_div_iff₀ hden_pos]
    have hth : thresh ≤ (N : ℝ) ^ γ := le_trans (le_max_right _ _) hNγ_big
    dsimp [thresh, t] at hth ⊢
    linarith
  obtain ⟨seq, hval, hdf, hlo, hhi, hbad⟩ :=
    asymmetric_amortized_query_thm N (w N) C β t t hN hw_ceil hC1 ht0 hβ1 hβw
      (by rwa [hfl]) (by rwa [hfl]) ht0 htu (embedStructure hSC D)
  rw [correctlyExecutesAsymmetric_embedStructure] at hbad
  refine ⟨seq, hval, hdf, hlo, hhi, fun hc => hbad ?_⟩
  refine ⟨hc.1, ?_⟩
  have hlen : (seq.length : ℝ) = (numInserts seq : ℝ) + (numLookups seq : ℝ) := by
    exact_mod_cast (numInserts_add_numLookups_of_df ∅ seq hdf).symm
  have hcost := hc.2
  rw [hlen] at hcost
  dsimp [t] at hcost ⊢
  linarith

private lemma two_ceil_logb_subpoly :
    Filter.Tendsto
      (fun N : ℕ =>
        Real.logb 2 ((2 * Nat.ceil (Real.logb 2 (N : ℝ)) : ℕ) : ℝ) / Real.logb 2 (N : ℝ))
      Filter.atTop (nhds 0) := by
  have hbound : ∀ᶠ N : ℕ in Filter.atTop,
      0 ≤ Real.logb 2 ((2 * Nat.ceil (Real.logb 2 (N : ℝ)) : ℕ) : ℝ) / Real.logb 2 (N : ℝ) ∧
      Real.logb 2 ((2 * Nat.ceil (Real.logb 2 (N : ℝ)) : ℕ) : ℝ) / Real.logb 2 (N : ℝ) ≤
        4 * Real.logb 2 (Real.logb 2 (N : ℝ)) / Real.logb 2 (N : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 16] with N hN
    have hlogN : (4 : ℝ) ≤ Real.logb 2 (N : ℝ) := by
      have h16 : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      calc (4 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (4 : ℕ)) := (logb_two_pow_nat 4).symm
        _ ≤ Real.logb 2 (N : ℝ) :=
            Real.logb_le_logb_of_le (by norm_num) (by positivity)
              (le_trans (by norm_num) h16)
    have hceil_ge : (1 : ℝ) ≤ (2 * Nat.ceil (Real.logb 2 (N : ℝ)) : ℝ) := by
      have h1 : (4 : ℝ) ≤ (Nat.ceil (Real.logb 2 (N : ℝ)) : ℝ) :=
        le_trans hlogN (Nat.le_ceil _)
      linarith
    have hceil_le : ((2 * Nat.ceil (Real.logb 2 (N : ℝ)) : ℕ) : ℝ) ≤
        (Real.logb 2 (N : ℝ)) ^ (4 : ℕ) := by
      have hlt : (Nat.ceil (Real.logb 2 (N : ℝ)) : ℝ) < Real.logb 2 (N : ℝ) + 1 :=
        Nat.ceil_lt_add_one (by linarith)
      have hx2 : 4 * Real.logb 2 (N : ℝ) ≤ (Real.logb 2 (N : ℝ)) ^ 2 := by nlinarith
      have hx4 : (Real.logb 2 (N : ℝ)) ^ 2 ≤ (Real.logb 2 (N : ℝ)) ^ 4 := by
        have hsq : (1 : ℝ) ≤ (Real.logb 2 (N : ℝ)) ^ 2 := by nlinarith
        have hpow : (Real.logb 2 (N : ℝ)) ^ 4 = ((Real.logb 2 (N : ℝ)) ^ 2) ^ 2 := by ring
        nlinarith
      push_cast
      linarith
    have hlog_nonneg : 0 ≤ Real.logb 2 ((2 * Nat.ceil (Real.logb 2 (N : ℝ)) : ℕ) : ℝ) :=
      Real.logb_nonneg (by norm_num) (by push_cast; linarith)
    refine ⟨div_nonneg hlog_nonneg (by linarith), ?_⟩
    apply div_le_div_of_nonneg_right _ (by linarith)
    calc Real.logb 2 ((2 * Nat.ceil (Real.logb 2 (N : ℝ)) : ℕ) : ℝ)
        ≤ Real.logb 2 ((Real.logb 2 (N : ℝ)) ^ (4 : ℕ)) :=
          Real.logb_le_logb_of_le (by norm_num) (by push_cast; linarith) hceil_le
      _ = 4 * Real.logb 2 (Real.logb 2 (N : ℝ)) := by rw [Real.logb_pow]; push_cast; ring
  have htop : Filter.Tendsto
      (fun N : ℕ => 4 * Real.logb 2 (Real.logb 2 (N : ℝ)) / Real.logb 2 (N : ℝ))
      Filter.atTop (nhds 0) := by
    have h0 : Filter.Tendsto (fun x : ℝ => Real.log x / x ^ (1 : ℝ)) Filter.atTop (nhds 0) :=
      (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero
    have h1 : Filter.Tendsto (fun x : ℝ => 4 * (Real.logb 2 x / x)) Filter.atTop (nhds 0) := by
      have ha : Filter.Tendsto (fun x : ℝ => (4 / Real.log 2) * (Real.log x / x ^ (1 : ℝ)))
          Filter.atTop (nhds ((4 / Real.log 2) * 0)) := h0.const_mul _
      rw [mul_zero] at ha
      refine ha.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
      rw [Real.rpow_one, Real.logb]
      ring
    have h2 := h1.comp tendsto_logb_atTop_nat
    refine h2.congr fun N => by simp [mul_div_assoc]
  exact squeeze_zero' (hbound.mono fun _ h => h.1) (hbound.mono fun _ h => h.2) htop

/-- **Corollary 2(a) (Tight superlinear-space worst-case lookup bound, sharpening
`arXiv:2612.15100v1` Cor. 6.6):** For `w = 2 ⌈log₂ N⌉`, `ε ∈ (0, 1)`, `η > 0` with `ε < 1 - η`,
`d = ⌊(1 - η) / ε⌋ ≥ 1`, and ANY `S ≤ N^(1 + ε)`, worst-case `≤ d`-probe lookups force
amortized update cost `> N ^ (η / (4 * depthExp d))`. -/
theorem cor2a_superlinear_space_worst_case
    (ε η : ℝ) (hε : 0 < ε) (hη : 0 < η) (hεη : ε < 1 - η) :
    let d : ℕ := Nat.floor ((1 - η) / ε)
    ∃ N₀ : ℕ, 16 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      let w : ℕ := 2 * Nat.ceil (Real.logb 2 (N : ℝ))
      ∀ S : ℕ, (S : ℝ) ≤ (N : ℝ) ^ (1 + ε) →
        ∀ D : MembershipStructure w S,
          ∃ seq : List (Op w),
            IsValidSeq N w seq ∧
            IsTrailingLookupSeq seq ∧
            seq.length = N ∧
            ¬ CorrectlyExecutesWorstCaseQuery D seq
              ((N : ℝ) ^ (η / (4 * (depthExp d : ℝ)))) d := by
  intro d
  have hd : 1 ≤ d := by
    apply Nat.le_floor
    rw [Nat.cast_one, one_le_div hε]
    linarith
  have hη_lt1 : η < 1 := by linarith
  have hmin : min 1 η = η := min_eq_right hη_lt1.le
  have hw_lo : ∀ᶠ N : ℕ in Filter.atTop,
      (((1 + ε) - 1) * (d : ℝ) + 1 + η) * Real.logb 2 (N : ℝ) ≤
        ((2 * Nat.ceil (Real.logb 2 (N : ℝ)) : ℕ) : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 16] with N hN
    have hlog0 : 0 ≤ Real.logb 2 (N : ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ N by omega))
    have hd_le : (d : ℝ) ≤ (1 - η) / ε := Nat.floor_le (div_nonneg (by linarith) hε.le)
    have hεd : ε * (d : ℝ) ≤ 1 - η := (le_div_iff₀' hε).mp hd_le
    have hcoef : ((1 + ε) - 1) * (d : ℝ) + 1 + η ≤ 2 := by linarith
    have hceil : Real.logb 2 (N : ℝ) ≤ (Nat.ceil (Real.logb 2 (N : ℝ)) : ℝ) := Nat.le_ceil _
    push_cast
    nlinarith
  simpa [hmin] using
    thm3b_poly_space_sharp_d_probe (1 + ε) (by linarith) d hd η hη
      (fun N => 2 * Nat.ceil (Real.logb 2 (N : ℝ))) hw_lo two_ceil_logb_subpoly

/-- **Corollary 2(b) (Tight `Ω(1 / ε)` superlinear-space amortized bound):**
For `w = 2 ⌈log₂ N⌉`, any fixed `ε ∈ (0, 1/4)` and `η ∈ (0, 1 - 2ε)` (so
`d = ⌊(1 - η) / ε⌋ ≥ 2`), and ANY `S ≤ N^(1 + ε)`, every deterministic exact membership
structure fails amortized cost `(d - 1) / 2 = Ω(1 / ε)` on some delete-free distinct sequence
of length `m ∈ [N, 2N]` (exponentially improving `arXiv:2612.15100v1` Cor. 6.6's
`Ω(log log(1 / ε))` to match the `O(1 / ε)` trie up to a constant factor). -/
theorem cor2b_superlinear_space_sharp_amortized
    (ε η : ℝ) (hε : 0 < ε) (hη : 0 < η) (hεη : 2 * ε < 1 - η) :
    let d : ℕ := Nat.floor ((1 - η) / ε)
    ∃ N₀ : ℕ, 16 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      let w : ℕ := 2 * Nat.ceil (Real.logb 2 (N : ℝ))
      ∀ S : ℕ, (S : ℝ) ≤ (N : ℝ) ^ (1 + ε) →
        ∀ D : MembershipStructure w S,
          ∃ seq : List (Op w),
            IsValidSeq N w seq ∧
            IsDeleteFreeDistinct seq ∧
            N ≤ seq.length ∧ seq.length ≤ 2 * N ∧
            ¬ CorrectlyExecutesWithinAmortized D seq (((d - 1 : ℕ) : ℝ) / 2) := by
  intro d
  have hd : 2 ≤ d := by
    apply Nat.le_floor
    rw [Nat.cast_ofNat, le_div_iff₀ hε]
    linarith
  have hw_lo : ∀ᶠ N : ℕ in Filter.atTop,
      (((1 + ε) - 1) * (d : ℝ) + 1 + η) * Real.logb 2 (N : ℝ) ≤
        ((2 * Nat.ceil (Real.logb 2 (N : ℝ)) : ℕ) : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 16] with N hN
    have hlog0 : 0 ≤ Real.logb 2 (N : ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ N by omega))
    have hd_le : (d : ℝ) ≤ (1 - η) / ε := Nat.floor_le (div_nonneg (by linarith) hε.le)
    have hεd : ε * (d : ℝ) ≤ 1 - η := (le_div_iff₀' hε).mp hd_le
    have hcoef : ((1 + ε) - 1) * (d : ℝ) + 1 + η ≤ 2 := by linarith
    have hceil : Real.logb 2 (N : ℝ) ≤ (Nat.ceil (Real.logb 2 (N : ℝ)) : ℝ) := Nat.le_ceil _
    push_cast
    nlinarith
  exact thm3b_poly_space_sharp_d_probe_amortized (1 + ε) (by linarith) d hd η hη
    (fun N => 2 * Nat.ceil (Real.logb 2 (N : ℝ))) hw_lo two_ceil_logb_subpoly

/-! ## 6. Theorem 3(a): Polynomial-Space Superconstant Lower Bound & Long Sequences -/

/-- **Theorem 3(a) (Polynomial-space superconstant lower bound):**
For EVERY constant `c > 1`, EVERY word-length function `w(N)` with `w(N) / log₂ N → +∞` and
`log₂(w(N)) / log₂ N → 0`, and EVERY real constant `T`, for all sufficiently large `N` and ALL
`S ≤ N^c`, every deterministic membership structure fails amortized cost `T` on some delete-free
distinct sequence of length `m ∈ [N, 2N]`. -/
theorem thm3a_poly_space_superconstant
    (c : ℝ) (hc : 1 < c)
    (w : ℕ → ℕ)
    (hw_ratio : Filter.Tendsto
      (fun N : ℕ => (w N : ℝ) / Real.logb 2 (N : ℝ)) Filter.atTop Filter.atTop)
    (hw_sub : Filter.Tendsto
      (fun N : ℕ => Real.logb 2 (w N : ℝ) / Real.logb 2 (N : ℝ)) Filter.atTop (nhds 0))
    (T : ℝ) :
    ∃ N₀ : ℕ, 16 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ∀ S : ℕ, (S : ℝ) ≤ (N : ℝ) ^ c →
        ∀ D : MembershipStructure (w N) S,
          ∃ seq : List (Op (w N)),
            IsValidSeq N (w N) seq ∧
            IsDeleteFreeDistinct seq ∧
            N ≤ seq.length ∧ seq.length ≤ 2 * N ∧
            ¬ CorrectlyExecutesWithinAmortized D seq T := by
  let t : ℝ := max T 0
  have ht0 : 0 ≤ t := le_max_right T 0
  let d : ℕ := Nat.floor (2 * t) + 1
  have hd : 1 ≤ d := by omega
  have hE_pos : (0 : ℝ) < (depthExp d : ℝ) := by
    have := depthExp_pos d
    positivity
  let wReq : ℝ :=
    max 1000000 (10000000 * ((d + 1 : ℕ) : ℝ) * (21 : ℝ) ^ d * (t + 2))
  have hw_atTop : Filter.Tendsto (fun N : ℕ => (w N : ℝ)) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro B
    have h1 := Filter.eventually_atTop.mp (hw_ratio.eventually_ge_atTop (max B 1))
    have h2 := Filter.eventually_atTop.mp (tendsto_logb_atTop_nat.eventually_ge_atTop 1)
    obtain ⟨N₁, hN₁⟩ := h1
    obtain ⟨N₂, hN₂⟩ := h2
    refine ⟨max N₁ N₂, fun N hN => ?_⟩
    have hrat := hN₁ N (le_trans (le_max_left _ _) hN)
    have hlog := hN₂ N (le_trans (le_max_right _ _) hN)
    have hmul := (le_div_iff₀ (by linarith : 0 < Real.logb 2 (N : ℝ))).mp hrat
    nlinarith [le_max_left B 1, le_max_right B 1]
  have h_rat : ∀ᶠ N : ℕ in Filter.atTop,
      ((c - 1) * (d : ℝ) + (d : ℝ) + 2) ≤ (w N : ℝ) / Real.logb 2 (N : ℝ) :=
    hw_ratio.eventually_ge_atTop _
  have h_sub : ∀ᶠ N : ℕ in Filter.atTop,
      Real.logb 2 (w N : ℝ) / Real.logb 2 (N : ℝ) ≤ 1 / (depthExp d : ℝ) :=
    (tendsto_order.mp hw_sub).2 (1 / (depthExp d : ℝ)) (by positivity) |>.mono fun _ h => h.le
  have h_wbig : ∀ᶠ N : ℕ in Filter.atTop, wReq ≤ (w N : ℝ) :=
    hw_atTop.eventually_ge_atTop wReq
  have h_logN : ∀ᶠ N : ℕ in Filter.atTop, (4 : ℝ) ≤ Real.logb 2 (N : ℝ) :=
    tendsto_logb_atTop_nat.eventually_ge_atTop 4
  have hall : ∀ᶠ N : ℕ in Filter.atTop,
      16 ≤ N ∧
      ((c - 1) * (d : ℝ) + (d : ℝ) + 2) ≤ (w N : ℝ) / Real.logb 2 (N : ℝ) ∧
      Real.logb 2 (w N : ℝ) / Real.logb 2 (N : ℝ) ≤ 1 / (depthExp d : ℝ) ∧
      wReq ≤ (w N : ℝ) ∧
      (4 : ℝ) ≤ Real.logb 2 (N : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 16, h_rat, h_sub, h_wbig, h_logN]
      with N a b c1 d1 e1
    exact ⟨a, b, c1, d1, e1⟩
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp hall
  refine ⟨max 16 N₁, le_max_left _ _, fun N hNge S hS D => ?_⟩
  obtain ⟨hN, hrat, hsub, hwbig, hlogN⟩ := hN₁ N (le_trans (le_max_right _ _) hNge)
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hlogN_pos : 0 < Real.logb 2 (N : ℝ) := by linarith
  have hw_mul : ((c - 1) * (d : ℝ) + (d : ℝ) + 2) * Real.logb 2 (N : ℝ) ≤ (w N : ℝ) :=
    (le_div_iff₀ hlogN_pos).mp hrat
  have hw_ceil : Nat.ceil (Real.logb 2 (N : ℝ)) + 2 ≤ w N := by
    apply ceil_logb_add_two_le_of_log_bound hN
    have : 0 ≤ (c - 1) * (d : ℝ) + (d : ℝ) := by
      have : 0 ≤ c - 1 := by linarith
      positivity
    nlinarith
  have hβ1 : 1000000 ≤ w N := by
    have : (1000000 : ℝ) ≤ (w N : ℝ) := le_trans (le_max_left _ _) hwbig
    exact_mod_cast this
  have hw_pos : (0 : ℝ) < (w N : ℝ) := by positivity
  let C : ℕ := S / N + 1
  obtain ⟨hC1, hSC, hC_le⟩ := space_factor_bound (show 1 ≤ N by omega) hc.le hS
  have hβN : (w N) ^ depthExp d ≤ N := by
    have h1 : Real.logb 2 (w N : ℝ) ≤ (1 / (depthExp d : ℝ)) * Real.logb 2 (N : ℝ) :=
      (div_le_iff₀ hlogN_pos).mp hsub
    have h2 : (depthExp d : ℝ) * Real.logb 2 (w N : ℝ) ≤ Real.logb 2 (N : ℝ) := by
      have := mul_le_mul_of_nonneg_left h1 hE_pos.le
      have hcancel : (depthExp d : ℝ) * (1 / (depthExp d : ℝ) * Real.logb 2 (N : ℝ)) =
          Real.logb 2 (N : ℝ) := by field_simp [hE_pos.ne']
      linarith
    have hr := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) h2
    have hlhs : (2 : ℝ) ^ ((depthExp d : ℝ) * Real.logb 2 (w N : ℝ)) =
        (((w N) ^ depthExp d : ℕ) : ℝ) := by
      rw [mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_logb (by norm_num) (by norm_num) hw_pos, Real.rpow_natCast]
      push_cast; rfl
    have hrhs : (2 : ℝ) ^ Real.logb 2 (N : ℝ) = (N : ℝ) :=
      Real.rpow_logb (by norm_num) (by norm_num) hNpos
    rw [hlhs, hrhs] at hr
    exact_mod_cast hr
  have hβU : (N : ℝ) * (C : ℝ) ^ d * (w N : ℝ) ^ depthExp d ≤ (2 : ℝ) ^ (w N) := by
    have hCd : (C : ℝ) ^ d ≤ (2 : ℝ) ^ d * (N : ℝ) ^ ((c - 1) * (d : ℝ)) := by
      calc (C : ℝ) ^ d ≤ (2 * (N : ℝ) ^ (c - 1)) ^ d :=
              pow_le_pow_left₀ (Nat.cast_nonneg C) hC_le d
        _ = (2 : ℝ) ^ d * ((N : ℝ) ^ (c - 1)) ^ d := mul_pow _ _ _
        _ = (2 : ℝ) ^ d * (N : ℝ) ^ ((c - 1) * (d : ℝ)) := by
              rw [← Real.rpow_natCast ((N : ℝ) ^ (c - 1)), ← Real.rpow_mul hNpos.le]
    have hβN_r : (w N : ℝ) ^ depthExp d ≤ (N : ℝ) := by exact_mod_cast hβN
    have h2d_le : (2 : ℝ) ^ d ≤ (N : ℝ) ^ (d : ℝ) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow (by norm_num) (by exact_mod_cast (show 2 ≤ N by omega))
        (Nat.cast_nonneg d)
    have h2w : (N : ℝ) ^ ((c - 1) * (d : ℝ) + (d : ℝ) + 2) ≤ (2 : ℝ) ^ (w N) := by
      have hr := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hw_mul
      have hlhs : (2 : ℝ) ^ (((c - 1) * (d : ℝ) + (d : ℝ) + 2) * Real.logb 2 (N : ℝ)) =
          (N : ℝ) ^ ((c - 1) * (d : ℝ) + (d : ℝ) + 2) := by
        rw [mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          Real.rpow_logb (by norm_num) (by norm_num) hNpos]
      rw [hlhs, Real.rpow_natCast] at hr
      exact hr
    calc (N : ℝ) * (C : ℝ) ^ d * (w N : ℝ) ^ depthExp d
        ≤ (N : ℝ) * ((2 : ℝ) ^ d * (N : ℝ) ^ ((c - 1) * (d : ℝ))) * (N : ℝ) := by gcongr
      _ ≤ (N : ℝ) * ((N : ℝ) ^ (d : ℝ) * (N : ℝ) ^ ((c - 1) * (d : ℝ))) * (N : ℝ) := by gcongr
      _ = (N : ℝ) ^ (1 : ℝ) * ((N : ℝ) ^ (d : ℝ) * (N : ℝ) ^ ((c - 1) * (d : ℝ))) *
            (N : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = (N : ℝ) ^ ((c - 1) * (d : ℝ) + (d : ℝ) + 2) := by
          rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos, ← Real.rpow_add hNpos]
          congr 1; ring
      _ ≤ (2 : ℝ) ^ (w N) := h2w
  have htu : t ≤ (w N : ℝ) / (10000000 * ((Nat.floor (2 * t) + 2 : ℕ) : ℝ) *
      (21 : ℝ) ^ (Nat.floor (2 * t) + 1)) - 2 := by
    have hd1 : Nat.floor (2 * t) + 1 = d := rfl
    have hd2 : Nat.floor (2 * t) + 2 = d + 1 := by omega
    rw [hd1, hd2]
    have hden_pos : (0 : ℝ) < 10000000 * ((d + 1 : ℕ) : ℝ) * (21 : ℝ) ^ d := by positivity
    rw [le_sub_iff_add_le, le_div_iff₀ hden_pos]
    have hwreq : 10000000 * ((d + 1 : ℕ) : ℝ) * (21 : ℝ) ^ d * (t + 2) ≤ (w N : ℝ) :=
      le_trans (le_max_right _ _) hwbig
    linarith
  obtain ⟨seq, hval, hdf, hlo, hhi, hbad⟩ :=
    asymmetric_amortized_query_thm N (w N) C (w N) t t hN hw_ceil hC1 ht0 hβ1 le_rfl
      hβN hβU ht0 htu (embedStructure hSC D)
  rw [correctlyExecutesAsymmetric_embedStructure] at hbad
  refine ⟨seq, hval, hdf, hlo, hhi, fun hc => hbad ?_⟩
  refine ⟨hc.1, ?_⟩
  have hlen : (seq.length : ℝ) = (numInserts seq : ℝ) + (numLookups seq : ℝ) := by
    exact_mod_cast (numInserts_add_numLookups_of_df ∅ seq hdf).symm
  have hT_le : T ≤ t := le_max_left T 0
  have hcost := hc.2
  rw [hlen] at hcost
  have hle2 : T * ((numInserts seq : ℝ) + (numLookups seq : ℝ)) ≤
      t * ((numInserts seq : ℝ) + (numLookups seq : ℝ)) :=
    mul_le_mul_of_nonneg_right hT_le (by positivity)
  linarith

/-! ### Long Sequences with Deletions, Arbitrary `M_init`, and Start-Up Credit `P_credit` -/

private def deleteInserted {w : ℕ} (seq : List (Op w)) : List (Op w) :=
  (seq.filterMap fun | .insert x => some x | _ => none).map Op.delete

private lemma deleteInserted_length_le {w : ℕ} (seq : List (Op w)) :
    (deleteInserted seq).length ≤ seq.length := by
  unfold deleteInserted
  rw [List.length_map]
  exact List.length_filterMap_le _ _

private lemma applyOps_map_delete {w : ℕ} (X : Finset (Fin (2 ^ w))) (ks : List (Fin (2 ^ w))) :
    applyOps X (ks.map Op.delete) = X \ ks.toFinset := by
  induction ks generalizing X with
  | nil => simp
  | cons x rest ih =>
      simp only [List.map_cons, applyOps, applyOp, ih, List.toFinset_cons]
      ext y
      simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]
      tauto

private lemma isValidSeqFrom_map_delete {w : ℕ} (N : ℕ) (X : Finset (Fin (2 ^ w)))
    (ks : List (Fin (2 ^ w))) (hX : X.card ≤ N) :
    IsValidSeqFrom N X (ks.map Op.delete) := by
  induction ks generalizing X with
  | nil => trivial
  | cons x rest ih =>
      simp only [List.map_cons, IsValidSeqFrom, applyOp]
      have hcard : (X.erase x).card ≤ N := le_trans (Finset.card_erase_le) hX
      exact ⟨hcard, ih (X.erase x) hcard⟩

private lemma applyOps_deleteFree_subset {w : ℕ} (X : Finset (Fin (2 ^ w)))
    (seq : List (Op w)) (hdf : IsDeleteFreeDistinctFrom X seq) :
    applyOps X seq ⊆ X ∪ (seq.filterMap fun | .insert x => some x | _ => none).toFinset := by
  induction seq generalizing X with
  | nil => simp [applyOps]
  | cons σ rest ih =>
      cases σ with
      | lookup x =>
          simpa [applyOps, applyOp] using ih X hdf
      | insert x =>
          have hsub := ih (insert x X) hdf.2
          intro y hy
          have hy' := hsub hy
          simp only [List.filterMap_cons, List.toFinset_cons, Finset.mem_union,
            Finset.mem_insert] at hy' ⊢
          tauto
      | delete x => exact False.elim hdf

private lemma applyOps_deleteFree_then_delete_empty {w : ℕ} (seq : List (Op w))
    (hdf : IsDeleteFreeDistinct seq) :
    applyOps ∅ (seq ++ deleteInserted seq) = ∅ := by
  rw [applyOps_append, deleteInserted, applyOps_map_delete]
  have hsub := applyOps_deleteFree_subset ∅ seq hdf
  rw [Finset.empty_union] at hsub
  exact Finset.sdiff_eq_empty_iff_subset.mpr hsub

private lemma isValidSeqFrom_replicate_lookup {w : ℕ} (N : ℕ) (X : Finset (Fin (2 ^ w)))
    (k : ℕ) (hX : X.card ≤ N) :
    IsValidSeqFrom N X (List.replicate k (Op.lookup 0)) := by
  induction k with
  | zero => trivial
  | succ k ih => exact ⟨hX, ih⟩

/-- **Theorem 3(a) (Arbitrarily long sequences with deletions, arbitrary initial memory `M_init`,
and arbitrary additive start-up credit `P_credit`):**
For every constant `c > 1`, word-length function `w` with `w(N) / log₂ N → +∞` and
`log₂(w(N)) / log₂ N → 0`, and constant `T : ℝ`, for all sufficiently large `N`, all `S ≤ N^c`,
all `D : MembershipStructure (w N) S`, all initial memories `M_init`, all target lengths
`m₀ ≥ N`, and all additive start-up credits `P_credit`, there is a valid operation sequence
`seq` of length `m ≥ m₀` on which `D` starting from `M_init` either answers some lookup
incorrectly or executes strictly more than `P_credit + T * seq.length` probes. -/
theorem thm3a_poly_space_long_with_deletions
    (c : ℝ) (hc : 1 < c)
    (w : ℕ → ℕ)
    (hw_ratio : Filter.Tendsto
      (fun N : ℕ => (w N : ℝ) / Real.logb 2 (N : ℝ)) Filter.atTop Filter.atTop)
    (hw_sub : Filter.Tendsto
      (fun N : ℕ => Real.logb 2 (w N : ℝ) / Real.logb 2 (N : ℝ)) Filter.atTop (nhds 0))
    (T : ℝ) :
    ∃ N₀ : ℕ, 16 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ∀ S : ℕ, (S : ℝ) ≤ (N : ℝ) ^ c →
        ∀ D : MembershipStructure (w N) S,
          ∀ M_init : Mem (w N) S,
            ∀ m₀ : ℕ, N ≤ m₀ →
              ∀ P_credit : ℝ,
                ∃ seq : List (Op (w N)),
                  IsValidSeq N (w N) seq ∧
                  m₀ ≤ seq.length ∧
                  let res := execSeqFrom D M_init ∅ seq
                  res.2.2.1 = false ∨ P_credit + T * (seq.length : ℝ) < (res.2.2.2 : ℝ) := by
  let B : ℝ := max T 1
  have hB1 : 1 ≤ B := le_max_right T 1
  have hTB : T ≤ B := le_max_left T 1
  obtain ⟨N₀, hN₀, hstep⟩ := thm3a_poly_space_superconstant c hc w hw_ratio hw_sub (4 * B)
  refine ⟨N₀, hN₀, fun N hN S hS D M_init m₀ hm₀ P_credit => ?_⟩
  let mTarget : ℕ := max m₀ (Nat.ceil (max P_credit 0 / B))
  have hmTarget_ge : m₀ ≤ mTarget := le_max_left _ _
  have hmTarget_pos : 1 ≤ mTarget := by
    have : 16 ≤ N := le_trans hN₀ hN
    omega
  -- Round loop: starting from `acc` with empty set state, append delete-free rounds + cleanup
  -- deletions until reaching length `≥ mTarget` or triggering an error.
  have hloop : ∀ (k : ℕ) (acc : List (Op (w N))),
      mTarget - acc.length ≤ k →
      acc.length < mTarget →
      IsValidSeqFrom N ∅ acc →
      applyOps ∅ acc = ∅ →
      (execSeqFrom D M_init ∅ acc).2.2.1 = true →
      (acc = [] ∨ 2 * B * (acc.length : ℝ) < ((execSeqFrom D M_init ∅ acc).2.2.2 : ℝ)) →
      ∃ seq : List (Op (w N)),
        IsValidSeq N (w N) seq ∧
        mTarget ≤ seq.length ∧
        let res := execSeqFrom D M_init ∅ seq
        res.2.2.1 = false ∨ 2 * B * (seq.length : ℝ) < (res.2.2.2 : ℝ) := by
    intro k
    induction k with
    | zero => intro acc hk hlt; omega
    | succ k ih =>
      intro acc hk hlt hval_acc hemp_acc hok_acc hcost_acc
      let M_cur : Mem (w N) S := (execSeqFrom D M_init ∅ acc).1
      obtain ⟨γ, hval_γ, hdf_γ, hlo_γ, hhi_γ, hbad_γ⟩ :=
        hstep N hN S hS (relabelStructure M_cur D)
      have hrel := execSeqFrom_relabelStructure_zero M_cur D ∅ γ
      have hbad_cur : (execSeqFrom D M_cur ∅ γ).2.2.1 = false ∨
          4 * B * (γ.length : ℝ) < ((execSeqFrom D M_cur ∅ γ).2.2.2 : ℝ) := by
        by_cases hok : (execSeqFrom D M_cur ∅ γ).2.2.1 = true
        · right
          by_contra hle
          push Not at hle
          apply hbad_γ
          refine ⟨?_, ?_⟩
          · rw [congrArg (fun p => p.2.1) hrel]; exact hok
          · rw [congrArg (fun p => p.2.2) hrel]; exact hle
        · left
          cases hb : (execSeqFrom D M_cur ∅ γ).2.2.1 with
          | false => rfl
          | true => exact False.elim (hok hb)
      rcases hbad_cur with herr_γ | hpr_γ
      · let pad := List.replicate (mTarget - (acc.length + γ.length))
          (Op.lookup (0 : Fin (2 ^ w N)))
        let seq := acc ++ (γ ++ pad)
        have hcard_γ : (applyOps ∅ γ).card ≤ N := by
          have h1 := applyOps_deleteFree_subset ∅ γ hdf_γ
          -- Actually use validity directly via `isValidSeqFrom_card_le` or last-step bound:
          -- Even simpler: `γ` has at most `N` inserts because `γ` is valid!
          have hcard_valid : ∀ (X : Finset (Fin (2 ^ w N))) (l : List (Op (w N))),
              X.card ≤ N → IsValidSeqFrom N X l → (applyOps X l).card ≤ N := by
            intro X l
            induction l generalizing X with
            | nil => intro hX _; exact hX
            | cons σ tl ih_l =>
                intro _ hv
                exact ih_l (applyOp X σ) hv.1 hv.2
          exact hcard_valid ∅ γ (by simp) hval_γ.2
        have hval_seq : IsValidSeq N (w N) seq := by
          refine ⟨by
            intro hnil
            have hlen0 := congrArg List.length hnil
            simp only [seq, pad, List.length_append, List.length_replicate,
              List.length_nil] at hlen0
            omega, ?_⟩
          rw [isValidSeqFrom_append]
          refine ⟨hval_acc, ?_⟩
          rw [hemp_acc, isValidSeqFrom_append]
          exact ⟨hval_γ.2, isValidSeqFrom_replicate_lookup N (applyOps ∅ γ) _ hcard_γ⟩
        refine ⟨seq, hval_seq, by simp [seq, pad]; omega, Or.inl ?_⟩
        simp only [seq, execSeqFrom_append]
        have hset_acc : (execSeqFrom D M_init ∅ acc).2.1 = ∅ := by
          rw [execSeqFrom_setState, hemp_acc]
        rw [hset_acc]
        change ((execSeqFrom D M_init ∅ acc).2.2.1 &&
            ((execSeqFrom D M_cur ∅ γ).2.2.1 && _)) = false
        rw [herr_γ]
        simp
      · let dels := deleteInserted γ
        let round := γ ++ dels
        have hround_le : round.length ≤ 2 * γ.length := by
          simp only [round, dels, List.length_append]
          have := deleteInserted_length_le γ
          omega
        have hround_lo : N ≤ round.length := by
          simp only [round, List.length_append]; omega
        have hcard_γ : (applyOps ∅ γ).card ≤ N := by
          have hcard_valid : ∀ (X : Finset (Fin (2 ^ w N))) (l : List (Op (w N))),
              X.card ≤ N → IsValidSeqFrom N X l → (applyOps X l).card ≤ N := by
            intro X l
            induction l generalizing X with
            | nil => intro hX _; exact hX
            | cons σ tl ih_l =>
                intro _ hv
                exact ih_l (applyOp X σ) hv.1 hv.2
          exact hcard_valid ∅ γ (by simp) hval_γ.2
        have hval_round : IsValidSeqFrom N ∅ round := by
          rw [isValidSeqFrom_append]
          exact ⟨hval_γ.2, isValidSeqFrom_map_delete N (applyOps ∅ γ) _ hcard_γ⟩
        have hemp_round : applyOps ∅ round = ∅ :=
          applyOps_deleteFree_then_delete_empty γ hdf_γ
        let acc' := acc ++ round
        have hval_acc' : IsValidSeqFrom N ∅ acc' := by
          rw [isValidSeqFrom_append, hemp_acc]
          exact ⟨hval_acc, hval_round⟩
        have hemp_acc' : applyOps ∅ acc' = ∅ := by
          rw [applyOps_append, hemp_acc, hemp_round]
        have hset_acc : (execSeqFrom D M_init ∅ acc).2.1 = ∅ := by
          rw [execSeqFrom_setState, hemp_acc]
        have hpr_round : 2 * B * (round.length : ℝ) <
            ((execSeqFrom D M_cur ∅ round).2.2.2 : ℝ) := by
          have h1 : (execSeqFrom D M_cur ∅ γ).2.2.2 ≤ (execSeqFrom D M_cur ∅ round).2.2.2 := by
            simp only [round, execSeqFrom_append]; omega
          have h2 : 2 * B * (round.length : ℝ) ≤ 4 * B * (γ.length : ℝ) := by
            have hr : (round.length : ℝ) ≤ 2 * (γ.length : ℝ) := by exact_mod_cast hround_le
            nlinarith
          exact lt_of_le_of_lt h2 (lt_of_lt_of_le hpr_γ (by exact_mod_cast h1))
        have hpr_acc' : 2 * B * (acc'.length : ℝ) <
            ((execSeqFrom D M_init ∅ acc').2.2.2 : ℝ) := by
          have hsum : (execSeqFrom D M_init ∅ acc').2.2.2 =
              (execSeqFrom D M_init ∅ acc).2.2.2 + (execSeqFrom D M_cur ∅ round).2.2.2 := by
            simp only [acc', execSeqFrom_append, hset_acc]; rfl
          have hlen_r : (acc'.length : ℝ) = (acc.length : ℝ) + (round.length : ℝ) := by
            simp [acc']
          have hpr_r : ((execSeqFrom D M_init ∅ acc').2.2.2 : ℝ) =
              ((execSeqFrom D M_init ∅ acc).2.2.2 : ℝ) +
                ((execSeqFrom D M_cur ∅ round).2.2.2 : ℝ) := by
            exact_mod_cast hsum
          rw [hlen_r, hpr_r]
          rcases hcost_acc with rfl | hgt
          · simp only [List.length_nil, Nat.cast_zero, zero_add]
            linarith [show (0 : ℝ) ≤ ((execSeqFrom D M_init ∅ []).2.2.2 : ℝ) by positivity]
          · linarith
        by_cases hdone : mTarget ≤ acc'.length
        · refine ⟨acc', ⟨by intro hnil; simp [hnil] at hdone; omega, hval_acc'⟩, hdone,
            Or.inr hpr_acc'⟩
        · by_cases hok' : (execSeqFrom D M_init ∅ acc').2.2.1 = true
          · exact ih acc' (by simp [acc']; have : 16 ≤ N := le_trans hN₀ hN; omega)
              (by omega) hval_acc' hemp_acc' hok' (Or.inr hpr_acc')
          · have hfalse' : (execSeqFrom D M_init ∅ acc').2.2.1 = false := by
              cases hb : (execSeqFrom D M_init ∅ acc').2.2.1 with
              | false => rfl
              | true => exact False.elim (hok' hb)
            let pad := List.replicate (mTarget - acc'.length) (Op.lookup (0 : Fin (2 ^ w N)))
            let seq := acc' ++ pad
            have hval_seq : IsValidSeq N (w N) seq := by
              refine ⟨by intro hnil; simp [seq, pad] at hnil; omega, ?_⟩
              rw [isValidSeqFrom_append, hemp_acc']
              exact ⟨hval_acc', isValidSeqFrom_replicate_lookup N ∅ _ (by simp)⟩
            refine ⟨seq, hval_seq, by simp [seq, pad]; omega, Or.inl ?_⟩
            simp only [seq, execSeqFrom_append, hfalse', Bool.false_and]
  obtain ⟨seq, hval, hlen, hres⟩ :=
    hloop mTarget [] (by simp) (by simp; omega) trivial rfl rfl (Or.inl rfl)
  refine ⟨seq, hval, le_trans hmTarget_ge hlen, hres.imp id fun hgt => ?_⟩
  have hm_ge : max P_credit 0 / B ≤ (seq.length : ℝ) := by
    have h1 : (Nat.ceil (max P_credit 0 / B) : ℝ) ≤ (mTarget : ℝ) := by
      exact_mod_cast le_max_right m₀ _
    have h2 : (mTarget : ℝ) ≤ (seq.length : ℝ) := by exact_mod_cast hlen
    exact (Nat.le_ceil _).trans (h1.trans h2)
  have hP_le : P_credit ≤ B * (seq.length : ℝ) := by
    have hm := (div_le_iff₀ (by linarith : 0 < B)).mp hm_ge
    linarith [le_max_left P_credit 0]
  have hT_le : T * (seq.length : ℝ) ≤ B * (seq.length : ℝ) :=
    mul_le_mul_of_nonneg_right hTB (Nat.cast_nonneg _)
  linarith

/-! ## 7. Theorem 4(a) & Quantitative Space/AMQ Bounds -/

/-- Effective logarithmic headroom `log₂ M = min(w - log₂ N, log₂(1/δ))` (with `log₂(1/0) = +∞`,
handled via `w - log₂ N` whenever `δ ≤ 0`). -/
noncomputable def amqLogM (N w : ℕ) (δ : ℝ) : ℝ :=
  if δ ≤ 0 then (w : ℝ) - Real.logb 2 (N : ℝ)
  else min ((w : ℝ) - Real.logb 2 (N : ℝ)) (Real.logb 2 (1 / δ))

/-- Generalized AMQ + space headroom
`Ψ(N, w, C, δ) = min(log₂ N / log₂ w, log₂ M / log₂(C * w))`. -/
noncomputable def amqHeadroom (N w C : ℕ) (δ : ℝ) : ℝ :=
  min (Real.logb 2 (N : ℝ) / Real.logb 2 (w : ℝ))
      (amqLogM N w δ / Real.logb 2 ((C : ℝ) * (w : ℝ)))

private lemma amqLogM_le_sub (N w : ℕ) (δ : ℝ) :
    amqLogM N w δ ≤ (w : ℝ) - Real.logb 2 (N : ℝ) := by
  unfold amqLogM
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _

private lemma amq_lambda_mul_le (N w : ℕ) (δ : ℝ) (hN : 1 ≤ N) (hδ : 0 ≤ δ) :
    (N : ℝ) * (1 + δ * (2 : ℝ) ^ w / (N : ℝ)) ≤
      2 * (2 : ℝ) ^ ((w : ℝ) - amqLogM N w δ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hrewrite : (N : ℝ) * (1 + δ * (2 : ℝ) ^ w / (N : ℝ)) = (N : ℝ) + δ * (2 : ℝ) ^ w := by
    field_simp [hNpos.ne']
  rw [hrewrite]
  have h1 : (N : ℝ) ≤ (2 : ℝ) ^ ((w : ℝ) - amqLogM N w δ) := by
    have hexp : Real.logb 2 (N : ℝ) ≤ (w : ℝ) - amqLogM N w δ := by
      linarith [amqLogM_le_sub N w δ]
    have hr := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp
    rwa [Real.rpow_logb (by norm_num) (by norm_num) hNpos] at hr
  have h2 : δ * (2 : ℝ) ^ w ≤ (2 : ℝ) ^ ((w : ℝ) - amqLogM N w δ) := by
    by_cases hδ0 : δ = 0
    · rw [hδ0, zero_mul]; positivity
    · have hδpos : 0 < δ := lt_of_le_of_ne hδ (Ne.symm hδ0)
      have hM_le : amqLogM N w δ ≤ Real.logb 2 (1 / δ) := by
        unfold amqLogM
        simp [not_le.mpr hδpos]
      have hr := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hM_le
      rw [Real.rpow_logb (by norm_num) (by norm_num) (by positivity)] at hr
      have hmul := mul_le_mul_of_nonneg_left hr hδpos.le
      have hcancel : δ * (1 / δ) = 1 := by field_simp [hδpos.ne']
      rw [hcancel] at hmul
      have hmul2 := mul_le_mul_of_nonneg_right hmul (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ ((w : ℝ) - amqLogM N w δ))
      rw [one_mul] at hmul2
      have hpow : (2 : ℝ) ^ amqLogM N w δ * (2 : ℝ) ^ ((w : ℝ) - amqLogM N w δ) = (2 : ℝ) ^ w := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        have : amqLogM N w δ + ((w : ℝ) - amqLogM N w δ) = (w : ℝ) := by ring
        rw [this, Real.rpow_natCast]
      calc δ * (2 : ℝ) ^ w
          = δ * ((2 : ℝ) ^ amqLogM N w δ * (2 : ℝ) ^ ((w : ℝ) - amqLogM N w δ)) := by rw [hpow]
        _ = (δ * (2 : ℝ) ^ amqLogM N w δ) * (2 : ℝ) ^ ((w : ℝ) - amqLogM N w δ) := by ring
        _ ≤ (2 : ℝ) ^ ((w : ℝ) - amqLogM N w δ) := hmul2
  linarith

/-- **Theorem 4(a) (Explicit quantitative lower bound for deterministic dynamic `δ`-AMQ
with general space `S = C * N`):**
Whenever `Q = min(log₂ N, log₂ M) / log₂ w ≥ 2^64`, `10^7 * (log₂ w)^7 ≤ w`, and
either `C = 1` or `log₂ M / log₂ C ≥ 8`, every deterministic `δ`-AMQ structure with `C * N` cells
fails amortized cost `(d - 1) / 2` where
`d = min(⌊log₂(log₂ Q) - 3⌋, ⌊(log₂ M / 2 - 1) / log₂ C⌋)` (or `⌊log₂(log₂ Q) - 3⌋` for `C = 1`). -/
theorem thm4a_amq_quantitative
    (N w C : ℕ) (δ : ℝ)
    (hN : 16 ≤ N)
    (hw : Nat.ceil (Real.logb 2 (N : ℝ)) + 2 ≤ w)
    (hC : 1 ≤ C)
    (hδ : 0 ≤ δ)
    (hw1 : 1000000 ≤ w)
    (hw7 : 10000000 * (Real.logb 2 (w : ℝ)) ^ 7 ≤ (w : ℝ))
    (hQ : (2 : ℝ) ^ (64 : ℕ) ≤
      min (Real.logb 2 (N : ℝ)) (amqLogM N w δ) / Real.logb 2 (w : ℝ))
    (hC_head : C = 1 ∨ 8 ≤ amqLogM N w δ / Real.logb 2 (C : ℝ))
    (D : MembershipStructure w (C * N)) :
    let M_log : ℝ := amqLogM N w δ
    let Q : ℝ := min (Real.logb 2 (N : ℝ)) M_log / Real.logb 2 (w : ℝ)
    let d₁ : ℕ := Nat.floor (Real.logb 2 (Real.logb 2 Q) - 3)
    let d₂ : ℕ := Nat.floor ((M_log / 2 - 1) / Real.logb 2 (C : ℝ))
    let d : ℕ := if C = 1 then d₁ else min d₁ d₂
    ∃ seq : List (Op w),
      IsValidSeq N w seq ∧
      IsDeleteFreeDistinct seq ∧
      N ≤ seq.length ∧ seq.length ≤ 2 * N ∧
      ¬ CorrectlyExecutesDeltaAMQWithinAmortized D δ seq (((d - 1 : ℕ) : ℝ) / 2) := by
  intro M_log Q d₁ d₂ d
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hw_ge2 : (2 : ℝ) ≤ (w : ℝ) := by exact_mod_cast (show 2 ≤ w by omega)
  have hw_pos : (0 : ℝ) < (w : ℝ) := by linarith
  have hlogw_ge1 : (1 : ℝ) ≤ Real.logb 2 (w : ℝ) := by
    calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)).symm
      _ ≤ Real.logb 2 (w : ℝ) := Real.logb_le_logb_of_le (by norm_num) (by norm_num) hw_ge2
  have hlogw_pos : 0 < Real.logb 2 (w : ℝ) := by linarith
  have hQ_pos : 0 < Q := lt_of_lt_of_le (by positivity) hQ
  have hlogQ_ge64 : (64 : ℝ) ≤ Real.logb 2 Q := by
    calc (64 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (64 : ℕ)) := (logb_two_pow_nat 64).symm
      _ ≤ Real.logb 2 Q := Real.logb_le_logb_of_le (by norm_num) (by positivity) hQ
  have hllQ_ge6 : (6 : ℝ) ≤ Real.logb 2 (Real.logb 2 Q) := by
    calc (6 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (6 : ℕ)) := (logb_two_pow_nat 6).symm
      _ ≤ Real.logb 2 (Real.logb 2 Q) :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity) (by norm_num; exact hlogQ_ge64)
  have hd₁_ge3 : 3 ≤ d₁ := Nat.le_floor (by push_cast; linarith)
  have hM_ge : (2 : ℝ) ^ (64 : ℕ) ≤ M_log := by
    have h1 : Q * Real.logb 2 (w : ℝ) ≤ M_log :=
      le_trans (le_of_eq (div_mul_cancel₀ _ hlogw_pos.ne')) (min_le_right _ _)
    have h2 : (2 : ℝ) ^ (64 : ℕ) * 1 ≤ Q * Real.logb 2 (w : ℝ) :=
      mul_le_mul hQ hlogw_ge1 (by norm_num) (by positivity)
    linarith
  have hd_ge3 : 3 ≤ d := by
    dsimp [d]
    split_ifs with hC1
    · exact hd₁_ge3
    · apply le_min hd₁_ge3
      have hC_ge2 : 2 ≤ C := by omega
      have hlogC_ge1 : (1 : ℝ) ≤ Real.logb 2 (C : ℝ) := by
        calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)).symm
          _ ≤ Real.logb 2 (C : ℝ) :=
              Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hC_ge2)
      have hC_rat : 8 ≤ M_log / Real.logb 2 (C : ℝ) := hC_head.resolve_left hC1
      apply Nat.le_floor
      have hdiv1 : 1 / Real.logb 2 (C : ℝ) ≤ 1 := div_le_one_of_le₀ hlogC_ge1 (by linarith)
      have hsub_eq : (M_log / 2 - 1) / Real.logb 2 (C : ℝ) =
          (1 / 2 : ℝ) * (M_log / Real.logb 2 (C : ℝ)) - 1 / Real.logb 2 (C : ℝ) := by ring
      push_cast
      linarith
  have hd_le_d₁ : d ≤ d₁ := by dsimp [d]; split_ifs <;> [exact le_rfl; exact min_le_left _ _]
  have hd_le_llQ : ((d + 3 : ℕ) : ℝ) ≤ Real.logb 2 (Real.logb 2 Q) := by
    have h1 : (d : ℝ) ≤ (d₁ : ℝ) := by exact_mod_cast hd_le_d₁
    have h2 : (d₁ : ℝ) ≤ Real.logb 2 (Real.logb 2 Q) - 3 := Nat.floor_le (by linarith)
    push_cast; linarith
  have h8pow_le : ((8 * 2 ^ d : ℕ) : ℝ) ≤ Real.logb 2 Q := by
    have hr := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hd_le_llQ
    have hlhs : (2 : ℝ) ^ ((d + 3 : ℕ) : ℝ) = ((8 * 2 ^ d : ℕ) : ℝ) := by
      rw [Real.rpow_natCast, pow_add]; norm_num; ring
    have hrhs : (2 : ℝ) ^ Real.logb 2 (Real.logb 2 Q) = Real.logb 2 Q :=
      Real.rpow_logb (by norm_num) (by norm_num) (by linarith)
    rwa [hlhs, hrhs] at hr
  have h2E_le_Q : (2 * depthExp d : ℝ) ≤ Q := by
    have h7_le : ((7 * 2 ^ d + 1 : ℕ) : ℝ) ≤ Real.logb 2 Q := by
      have : 7 * 2 ^ d + 1 ≤ 8 * 2 ^ d := by
        have := Nat.one_le_two_pow (n := d); omega
      exact le_trans (by exact_mod_cast this) h8pow_le
    have hr := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) h7_le
    have hlhs : (2 : ℝ) ^ ((7 * 2 ^ d + 1 : ℕ) : ℝ) = ((2 * 128 ^ (2 ^ d) : ℕ) : ℝ) := by
      rw [Real.rpow_natCast]
      have hnat : 2 ^ (7 * 2 ^ d + 1) = 2 * 128 ^ (2 ^ d) := by
        rw [pow_succ', pow_mul]; norm_num
      exact_mod_cast hnat
    have hrhs : (2 : ℝ) ^ Real.logb 2 Q = Q :=
      Real.rpow_logb (by norm_num) (by norm_num) hQ_pos
    rw [hlhs, hrhs] at hr
    have hd2 : 2 * depthExp d ≤ 2 * 128 ^ (2 ^ d) :=
      Nat.mul_le_mul_left 2 (depthExp_le_thm d)
    have hcast : (2 * depthExp d : ℝ) = ((2 * depthExp d : ℕ) : ℝ) := by push_cast; rfl
    rw [hcast]
    exact le_trans (by exact_mod_cast hd2) hr
  have hEmul : (depthExp d : ℝ) * Real.logb 2 (w : ℝ) ≤
      min (Real.logb 2 (N : ℝ)) M_log / 2 := by
    have h1 : (depthExp d : ℝ) ≤ Q / 2 := by linarith
    have h2 := mul_le_mul_of_nonneg_right h1 hlogw_pos.le
    have hEq : Q / 2 * Real.logb 2 (w : ℝ) = min (Real.logb 2 (N : ℝ)) M_log / 2 := by
      dsimp [Q]; field_simp [hlogw_pos.ne']
    linarith
  have hβN : w ^ depthExp d ≤ N := by
    have hlogN0 : 0 ≤ Real.logb 2 (N : ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ N by omega))
    have h1 : (depthExp d : ℝ) * Real.logb 2 (w : ℝ) ≤ Real.logb 2 (N : ℝ) := by
      have hm := min_le_left (Real.logb 2 (N : ℝ)) M_log
      linarith
    have hr := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) h1
    have hlhs : (2 : ℝ) ^ ((depthExp d : ℝ) * Real.logb 2 (w : ℝ)) =
        ((w ^ depthExp d : ℕ) : ℝ) := by
      rw [mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_logb (by norm_num) (by norm_num) hw_pos, Real.rpow_natCast]
      push_cast; rfl
    have hrhs : (2 : ℝ) ^ Real.logb 2 (N : ℝ) = (N : ℝ) :=
      Real.rpow_logb (by norm_num) (by norm_num) hNpos
    rw [hlhs, hrhs] at hr
    exact_mod_cast hr
  have hβU : (N : ℝ) * (C : ℝ) ^ d * (1 + δ * (2 : ℝ) ^ w / (N : ℝ)) *
      (w : ℝ) ^ depthExp d ≤ (2 : ℝ) ^ w := by
    have hΛ := amq_lambda_mul_le N w δ (by omega) hδ
    have hdC : 1 + (d : ℝ) * Real.logb 2 (C : ℝ) ≤ M_log / 2 := by
      by_cases hC1 : C = 1
      · rw [hC1, Nat.cast_one, Real.logb_one, mul_zero, add_zero]
        have : (2 : ℝ) ^ (64 : ℕ) ≥ 4 := by norm_num
        linarith
      · have hC_ge2 : 2 ≤ C := by omega
        have hlogC_pos : 0 < Real.logb 2 (C : ℝ) := by
          have : (1 : ℝ) ≤ Real.logb 2 (C : ℝ) := by
            calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)).symm
              _ ≤ Real.logb 2 (C : ℝ) :=
                  Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hC_ge2)
          linarith
        have hd_le_d₂ : d ≤ d₂ := by dsimp [d]; simp [hC1]
        have hM4 : (4 : ℝ) ≤ M_log := le_trans (by norm_num) hM_ge
        have hd₂_le : (d₂ : ℝ) ≤ (M_log / 2 - 1) / Real.logb 2 (C : ℝ) :=
          Nat.floor_le (div_nonneg (by linarith) hlogC_pos.le)
        have h1 : (d : ℝ) ≤ (M_log / 2 - 1) / Real.logb 2 (C : ℝ) :=
          le_trans (by exact_mod_cast hd_le_d₂) hd₂_le
        have h2 := (le_div_iff₀ hlogC_pos).mp h1
        linarith
    have hsum : ((w : ℝ) - M_log) + 1 + (d : ℝ) * Real.logb 2 (C : ℝ) +
        (depthExp d : ℝ) * Real.logb 2 (w : ℝ) ≤ (w : ℝ) := by
      have hm := min_le_right (Real.logb 2 (N : ℝ)) M_log
      linarith
    have hr := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hsum
    have hCpos : (0 : ℝ) < (C : ℝ) := by positivity
    have hlhs : (2 : ℝ) ^ (((w : ℝ) - M_log) + 1 + (d : ℝ) * Real.logb 2 (C : ℝ) +
          (depthExp d : ℝ) * Real.logb 2 (w : ℝ)) =
        (2 * (2 : ℝ) ^ ((w : ℝ) - M_log)) * (C : ℝ) ^ d * (w : ℝ) ^ depthExp d := by
      rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        Real.rpow_one,
        mul_comm (d : ℝ), Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_logb (by norm_num) (by norm_num) hCpos, Real.rpow_natCast,
        mul_comm (depthExp d : ℝ), Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_logb (by norm_num) (by norm_num) hw_pos, Real.rpow_natCast]
      ring
    rw [hlhs, Real.rpow_natCast] at hr
    calc (N : ℝ) * (C : ℝ) ^ d * (1 + δ * (2 : ℝ) ^ w / (N : ℝ)) * (w : ℝ) ^ depthExp d
        = ((N : ℝ) * (1 + δ * (2 : ℝ) ^ w / (N : ℝ))) * (C : ℝ) ^ d * (w : ℝ) ^ depthExp d := by ring
      _ ≤ (2 * (2 : ℝ) ^ ((w : ℝ) - M_log)) * (C : ℝ) ^ d * (w : ℝ) ^ depthExp d := by gcongr
      _ ≤ (2 : ℝ) ^ w := hr
  let t : ℝ := ((d - 1 : ℕ) : ℝ) / 2
  have ht0 : 0 ≤ t := by positivity
  have hfl : Nat.floor (2 * t) + 1 = d := by
    have h2t : 2 * t = ((d - 1 : ℕ) : ℝ) := by dsimp [t]; ring
    rw [h2t, Nat.floor_natCast]; omega
  have hQ_le_w : Q ≤ (w : ℝ) := by
    have hlogN0 : 0 ≤ Real.logb 2 (N : ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ N by omega))
    have hnum_le : min (Real.logb 2 (N : ℝ)) M_log ≤ (w : ℝ) := by
      have hm := min_le_right (Real.logb 2 (N : ℝ)) M_log
      linarith [amqLogM_le_sub N w δ]
    have hnum_nonneg : 0 ≤ min (Real.logb 2 (N : ℝ)) M_log := by
      have : 0 ≤ Q * Real.logb 2 (w : ℝ) := by positivity
      have hEq : Q * Real.logb 2 (w : ℝ) = min (Real.logb 2 (N : ℝ)) M_log :=
        div_mul_cancel₀ _ hlogw_pos.ne'
      linarith
    calc Q = min (Real.logb 2 (N : ℝ)) M_log / Real.logb 2 (w : ℝ) := rfl
      _ ≤ min (Real.logb 2 (N : ℝ)) M_log / 1 :=
          div_le_div_of_nonneg_left hnum_nonneg (by norm_num) hlogw_ge1
      _ ≤ (w : ℝ) := by simpa using hnum_le
  have htu : t ≤ (w : ℝ) / (10000000 * ((Nat.floor (2 * t) + 2 : ℕ) : ℝ) *
      (21 : ℝ) ^ (Nat.floor (2 * t) + 1)) - 2 := by
    have hfl2 : Nat.floor (2 * t) + 2 = d + 1 := by omega
    rw [hfl, hfl2]
    have hden_pos : (0 : ℝ) < 10000000 * ((d + 1 : ℕ) : ℝ) * (21 : ℝ) ^ d := by positivity
    rw [le_sub_iff_add_le, le_div_iff₀ hden_pos]
    have h2d_le_logw : ((2 ^ d : ℕ) : ℝ) ≤ Real.logb 2 (w : ℝ) := by
      have h1 : ((2 ^ d : ℕ) : ℝ) ≤ ((8 * 2 ^ d : ℕ) : ℝ) := by
        exact_mod_cast (show 2 ^ d ≤ 8 * 2 ^ d by omega)
      have h2 : Real.logb 2 Q ≤ Real.logb 2 (w : ℝ) :=
        Real.logb_le_logb_of_le (by norm_num) hQ_pos hQ_le_w
      exact le_trans (le_trans h1 h8pow_le) h2
    have h128d_le : ((128 ^ d : ℕ) : ℝ) ≤ (Real.logb 2 (w : ℝ)) ^ 7 := by
      have hp := pow_le_pow_left₀ (Nat.cast_nonneg (2 ^ d)) h2d_le_logw 7
      have heq : (2 ^ d) ^ 7 = 128 ^ d := by rw [← pow_mul, mul_comm d 7, pow_mul]; norm_num
      have hcast : (((2 ^ d : ℕ) : ℝ) ^ 7) = ((128 ^ d : ℕ) : ℝ) := by
        rw [← heq]; push_cast; rfl
      linarith
    have ht2_le : t + 2 ≤ ((d + 2 : ℕ) : ℝ) := by
      dsimp [t]
      have : ((d - 1 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.sub_le d 1
      push_cast; linarith
    have hnat := d_mul_21_pow_le_128_pow d (by omega)
    have hnat_r : ((d + 1 : ℕ) : ℝ) * ((d + 2 : ℕ) : ℝ) * (21 : ℝ) ^ d ≤ ((128 ^ d : ℕ) : ℝ) := by
      exact_mod_cast hnat
    calc (t + 2) * (10000000 * ((d + 1 : ℕ) : ℝ) * (21 : ℝ) ^ d)
        ≤ ((d + 2 : ℕ) : ℝ) * (10000000 * ((d + 1 : ℕ) : ℝ) * (21 : ℝ) ^ d) := by gcongr
      _ = 10000000 * (((d + 1 : ℕ) : ℝ) * ((d + 2 : ℕ) : ℝ) * (21 : ℝ) ^ d) := by ring
      _ ≤ 10000000 * ((128 ^ d : ℕ) : ℝ) := by gcongr
      _ ≤ 10000000 * (Real.logb 2 (w : ℝ)) ^ 7 := by gcongr
      _ ≤ (w : ℝ) := hw7
  obtain ⟨seq, hval, hdf, hlo, hhi, hbad⟩ :=
    theorem1b_delta_amq_amortized_query N w C w δ t t hN hw hC hδ ht0 hw1 le_rfl
      (by rwa [hfl]) (by rwa [hfl]) ht0 htu D
  refine ⟨seq, hval, hdf, hlo, hhi, fun hc => hbad ?_⟩
  refine ⟨hc.1, ?_⟩
  have hlen : (seq.length : ℝ) = (numInserts seq : ℝ) + (numLookups seq : ℝ) := by
    exact_mod_cast (numInserts_add_numLookups_of_df ∅ seq hdf).symm
  have hcost := hc.2
  rw [hlen] at hcost
  dsimp [t] at hcost ⊢
  linarith

/-- **Theorem 4(a) (Unified space + false-positive superconstant lower bound):**
For any parameter sequences `w(N)`, `C(N) ≥ 1`, `δ(N) ≥ 0` with `w(N) ≥ ⌈log₂ N⌉ + 2` and
generalized headroom `amqHeadroom N (w N) (C N) (δ N) → +∞`, no deterministic dynamic `δ`-AMQ
structure with `C(N) * N` cells achieves constant amortized probe cost `T`. -/
theorem thm4a_amq_headroom_superconstant
    (w C : ℕ → ℕ) (δ : ℕ → ℝ)
    (hvalid : ∀ᶠ N : ℕ in Filter.atTop,
      1 ≤ C N ∧ 0 ≤ δ N ∧ Nat.ceil (Real.logb 2 (N : ℝ)) + 2 ≤ w N)
    (hΨ : Filter.Tendsto (fun N : ℕ => amqHeadroom N (w N) (C N) (δ N))
      Filter.atTop Filter.atTop)
    (T : ℝ) :
    ∃ N₀ : ℕ, 16 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ∀ D : MembershipStructure (w N) (C N * N),
        ∃ seq : List (Op (w N)),
          IsValidSeq N (w N) seq ∧
          IsDeleteFreeDistinct seq ∧
          N ≤ seq.length ∧ seq.length ≤ 2 * N ∧
          ¬ CorrectlyExecutesDeltaAMQWithinAmortized D (δ N) seq T := by
  let t : ℝ := max T 0
  have ht0 : 0 ≤ t := le_max_right T 0
  let d : ℕ := Nat.floor (2 * t) + 1
  have hd : 1 ≤ d := by omega
  let wReq : ℝ :=
    max 1000000 (10000000 * ((d + 1 : ℕ) : ℝ) * (21 : ℝ) ^ d * (t + 2))
  let Kreq : ℝ := ((1 + d + depthExp d : ℕ) : ℝ)
  have hw_atTop : Filter.Tendsto (fun N : ℕ => (w N : ℝ)) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro B
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp hvalid
    obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp (tendsto_logb_atTop_nat.eventually_ge_atTop B)
    refine ⟨max N₁ N₂, fun N hN => ?_⟩
    have hwN := (hN₁ N (le_trans (le_max_left _ _) hN)).2.2
    have hlog := hN₂ N (le_trans (le_max_right _ _) hN)
    have hceil : Real.logb 2 (N : ℝ) ≤ (Nat.ceil (Real.logb 2 (N : ℝ)) : ℝ) := Nat.le_ceil _
    have hw_r : ((Nat.ceil (Real.logb 2 (N : ℝ)) + 2 : ℕ) : ℝ) ≤ (w N : ℝ) := by
      exact_mod_cast hwN
    push_cast at hw_r
    linarith
  have hall : ∀ᶠ N : ℕ in Filter.atTop,
      16 ≤ N ∧
      1 ≤ C N ∧ 0 ≤ δ N ∧ Nat.ceil (Real.logb 2 (N : ℝ)) + 2 ≤ w N ∧
      wReq ≤ (w N : ℝ) ∧
      Kreq ≤ amqHeadroom N (w N) (C N) (δ N) := by
    filter_upwards [Filter.eventually_ge_atTop 16, hvalid,
      hw_atTop.eventually_ge_atTop wReq, hΨ.eventually_ge_atTop Kreq] with N h1 h2 h3 h4
    exact ⟨h1, h2.1, h2.2.1, h2.2.2, h3, h4⟩
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp hall
  refine ⟨max 16 N₁, le_max_left _ _, fun N hNge D => ?_⟩
  obtain ⟨hN, hC, hδ, hw, hwbig, hK⟩ := hN₁ N (le_trans (le_max_right _ _) hNge)
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hβ1 : 1000000 ≤ w N := by
    have : (1000000 : ℝ) ≤ (w N : ℝ) := le_trans (le_max_left _ _) hwbig
    exact_mod_cast this
  have hw_pos : (0 : ℝ) < (w N : ℝ) := by positivity
  have hCpos : (0 : ℝ) < (C N : ℝ) := by positivity
  have hw_ge2 : (2 : ℝ) ≤ (w N : ℝ) := by exact_mod_cast (show 2 ≤ w N by omega)
  have hC_ge1 : (1 : ℝ) ≤ (C N : ℝ) := by exact_mod_cast hC
  have hlogw_ge1 : (1 : ℝ) ≤ Real.logb 2 (w N : ℝ) := by
    calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)).symm
      _ ≤ Real.logb 2 (w N : ℝ) := Real.logb_le_logb_of_le (by norm_num) (by norm_num) hw_ge2
  have hlogC_nonneg : 0 ≤ Real.logb 2 (C N : ℝ) := Real.logb_nonneg (by norm_num) hC_ge1
  have hlogCw_eq : Real.logb 2 ((C N : ℝ) * (w N : ℝ)) =
      Real.logb 2 (C N : ℝ) + Real.logb 2 (w N : ℝ) :=
    Real.logb_mul hCpos.ne' hw_pos.ne'
  have hlogCw_ge1 : (1 : ℝ) ≤ Real.logb 2 ((C N : ℝ) * (w N : ℝ)) := by linarith
  have hK1 : Kreq ≤ Real.logb 2 (N : ℝ) / Real.logb 2 (w N : ℝ) :=
    le_trans hK (min_le_left _ _)
  have hK2 : Kreq ≤ amqLogM N (w N) (δ N) / Real.logb 2 ((C N : ℝ) * (w N : ℝ)) :=
    le_trans hK (min_le_right _ _)
  have hβN : (w N) ^ depthExp d ≤ N := by
    have h1 : Kreq * Real.logb 2 (w N : ℝ) ≤ Real.logb 2 (N : ℝ) :=
      (le_div_iff₀ (by linarith)).mp hK1
    have h2 : (depthExp d : ℝ) * Real.logb 2 (w N : ℝ) ≤ Real.logb 2 (N : ℝ) := by
      have hK_ge : (depthExp d : ℝ) ≤ Kreq := by
        dsimp [Kreq]; push_cast; linarith
      nlinarith
    have hr := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) h2
    have hlhs : (2 : ℝ) ^ ((depthExp d : ℝ) * Real.logb 2 (w N : ℝ)) =
        (((w N) ^ depthExp d : ℕ) : ℝ) := by
      rw [mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_logb (by norm_num) (by norm_num) hw_pos, Real.rpow_natCast]
      push_cast; rfl
    have hrhs : (2 : ℝ) ^ Real.logb 2 (N : ℝ) = (N : ℝ) :=
      Real.rpow_logb (by norm_num) (by norm_num) hNpos
    rw [hlhs, hrhs] at hr
    exact_mod_cast hr
  have hβU : (N : ℝ) * (C N : ℝ) ^ d * (1 + δ N * (2 : ℝ) ^ (w N) / (N : ℝ)) *
      (w N : ℝ) ^ depthExp d ≤ (2 : ℝ) ^ (w N) := by
    have hΛ := amq_lambda_mul_le N (w N) (δ N) (by omega) hδ
    have hM_ge : Kreq * Real.logb 2 ((C N : ℝ) * (w N : ℝ)) ≤ amqLogM N (w N) (δ N) :=
      (le_div_iff₀ (by linarith)).mp hK2
    have hsum : ((w N : ℝ) - amqLogM N (w N) (δ N)) + 1 + (d : ℝ) * Real.logb 2 (C N : ℝ) +
        (depthExp d : ℝ) * Real.logb 2 (w N : ℝ) ≤ (w N : ℝ) := by
      have h1 : 1 + (d : ℝ) * Real.logb 2 (C N : ℝ) + (depthExp d : ℝ) * Real.logb 2 (w N : ℝ) ≤
          Kreq * Real.logb 2 ((C N : ℝ) * (w N : ℝ)) := by
        rw [hlogCw_eq]
        dsimp [Kreq]
        push_cast
        nlinarith
      linarith
    have hr := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hsum
    have hlhs : (2 : ℝ) ^ (((w N : ℝ) - amqLogM N (w N) (δ N)) + 1 +
          (d : ℝ) * Real.logb 2 (C N : ℝ) + (depthExp d : ℝ) * Real.logb 2 (w N : ℝ)) =
        (2 * (2 : ℝ) ^ ((w N : ℝ) - amqLogM N (w N) (δ N))) *
          (C N : ℝ) ^ d * (w N : ℝ) ^ depthExp d := by
      rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        Real.rpow_one,
        mul_comm (d : ℝ), Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_logb (by norm_num) (by norm_num) hCpos, Real.rpow_natCast,
        mul_comm (depthExp d : ℝ), Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_logb (by norm_num) (by norm_num) hw_pos, Real.rpow_natCast]
      ring
    rw [hlhs, Real.rpow_natCast] at hr
    calc (N : ℝ) * (C N : ℝ) ^ d * (1 + δ N * (2 : ℝ) ^ (w N) / (N : ℝ)) * (w N : ℝ) ^ depthExp d
        = ((N : ℝ) * (1 + δ N * (2 : ℝ) ^ (w N) / (N : ℝ))) *
            (C N : ℝ) ^ d * (w N : ℝ) ^ depthExp d := by ring
      _ ≤ (2 * (2 : ℝ) ^ ((w N : ℝ) - amqLogM N (w N) (δ N))) *
            (C N : ℝ) ^ d * (w N : ℝ) ^ depthExp d := by gcongr
      _ ≤ (2 : ℝ) ^ (w N) := hr
  have htu : t ≤ (w N : ℝ) / (10000000 * ((Nat.floor (2 * t) + 2 : ℕ) : ℝ) *
      (21 : ℝ) ^ (Nat.floor (2 * t) + 1)) - 2 := by
    have hd1 : Nat.floor (2 * t) + 1 = d := rfl
    have hd2 : Nat.floor (2 * t) + 2 = d + 1 := by omega
    rw [hd1, hd2]
    have hden_pos : (0 : ℝ) < 10000000 * ((d + 1 : ℕ) : ℝ) * (21 : ℝ) ^ d := by positivity
    rw [le_sub_iff_add_le, le_div_iff₀ hden_pos]
    have hwreq : 10000000 * ((d + 1 : ℕ) : ℝ) * (21 : ℝ) ^ d * (t + 2) ≤ (w N : ℝ) :=
      le_trans (le_max_right _ _) hwbig
    linarith
  obtain ⟨seq, hval, hdf, hlo, hhi, hbad⟩ :=
    theorem1b_delta_amq_amortized_query N (w N) (C N) (w N) (δ N) t t
      hN hw hC hδ ht0 hβ1 le_rfl hβN hβU ht0 htu D
  refine ⟨seq, hval, hdf, hlo, hhi, fun hc => hbad ?_⟩
  refine ⟨hc.1, ?_⟩
  have hlen : (seq.length : ℝ) = (numInserts seq : ℝ) + (numLookups seq : ℝ) := by
    exact_mod_cast (numInserts_add_numLookups_of_df ∅ seq hdf).symm
  have hT_le : T ≤ t := le_max_left T 0
  have hcost := hc.2
  rw [hlen] at hcost
  have hle2 : T * ((numInserts seq : ℝ) + (numLookups seq : ℝ)) ≤
      t * ((numInserts seq : ℝ) + (numLookups seq : ℝ)) :=
    mul_le_mul_of_nonneg_right hT_le (by positivity)
  linarith

/-- **Linear-space polylog-error barrier (specialization of Theorem 4(a)):**
In linear space `S = C * N` (constant `C ≥ 1`) with `w(N) = 2 ⌈log₂ N⌉`, whenever
`δ(N) > 0` satisfies `log₂(1 / δ(N)) / log₂(log₂ N) → +∞` (i.e., `δ(N) = (log N)^(-ω(1))`),
no deterministic dynamic `δ`-AMQ structure achieves `O(1)` amortized probe cost. -/
theorem thm4a_amq_linear_space_polylog_barrier
    (C : ℕ) (hC : 1 ≤ C) (δ : ℕ → ℝ)
    (hδpos : ∀ᶠ N : ℕ in Filter.atTop, 0 < δ N)
    (hδ_super : Filter.Tendsto
      (fun N : ℕ => Real.logb 2 (1 / δ N) / Real.logb 2 (Real.logb 2 (N : ℝ)))
      Filter.atTop Filter.atTop)
    (T : ℝ) :
    ∃ N₀ : ℕ, 16 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      let w : ℕ := 2 * Nat.ceil (Real.logb 2 (N : ℝ))
      ∀ D : MembershipStructure w (C * N),
        ∃ seq : List (Op w),
          IsValidSeq N w seq ∧
          IsDeleteFreeDistinct seq ∧
          N ≤ seq.length ∧ seq.length ≤ 2 * N ∧
          ¬ CorrectlyExecutesDeltaAMQWithinAmortized D (δ N) seq T := by
  let w : ℕ → ℕ := fun N => 2 * Nat.ceil (Real.logb 2 (N : ℝ))
  have hvalid : ∀ᶠ N : ℕ in Filter.atTop,
      1 ≤ C ∧ 0 ≤ δ N ∧ Nat.ceil (Real.logb 2 (N : ℝ)) + 2 ≤ w N := by
    filter_upwards [Filter.eventually_ge_atTop 16, hδpos] with N hN hdp
    have hlog4 : (4 : ℝ) ≤ Real.logb 2 (N : ℝ) := by
      calc (4 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (4 : ℕ)) := (logb_two_pow_nat 4).symm
        _ ≤ Real.logb 2 (N : ℝ) :=
            Real.logb_le_logb_of_le (by norm_num) (by positivity)
              (by norm_num; exact_mod_cast hN)
    have hceil4 : 4 ≤ Nat.ceil (Real.logb 2 (N : ℝ)) :=
      Nat.le_ceil (Real.logb 2 (N : ℝ)) |> fun h => by exact_mod_cast (le_trans hlog4 h)
    refine ⟨hC, hdp.le, ?_⟩
    dsimp [w]; omega
  have hΨ : Filter.Tendsto (fun N : ℕ => amqHeadroom N (w N) C (δ N))
      Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro B
    let B' : ℝ := max B 1
    have h1 : ∀ᶠ N : ℕ in Filter.atTop,
        Real.logb 2 (w N : ℝ) / Real.logb 2 (N : ℝ) ≤ 1 / (2 * B') := by
      have := (tendsto_order.mp two_ceil_logb_subpoly).2 (1 / (2 * B')) (by positivity)
      exact this.mono fun _ h => h.le
    have h2 : ∀ᶠ N : ℕ in Filter.atTop,
        2 * B' ≤ Real.logb 2 (1 / δ N) / Real.logb 2 (Real.logb 2 (N : ℝ)) :=
      hδ_super.eventually_ge_atTop (2 * B')
    have h3 : ∀ᶠ N : ℕ in Filter.atTop,
        max ((4 * (C : ℝ)) ^ (2 : ℕ)) 16 ≤ Real.logb 2 (N : ℝ) :=
      tendsto_logb_atTop_nat.eventually_ge_atTop _
    have hall : ∀ᶠ N : ℕ in Filter.atTop,
        16 ≤ N ∧ 0 < δ N ∧
        Real.logb 2 (w N : ℝ) / Real.logb 2 (N : ℝ) ≤ 1 / (2 * B') ∧
        2 * B' ≤ Real.logb 2 (1 / δ N) / Real.logb 2 (Real.logb 2 (N : ℝ)) ∧
        max ((4 * (C : ℝ)) ^ (2 : ℕ)) 16 ≤ Real.logb 2 (N : ℝ) := by
      filter_upwards [Filter.eventually_ge_atTop 16, hδpos, h1, h2, h3] with N a b c1 d1 e1
      exact ⟨a, b, c1, d1, e1⟩
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp hall
    refine ⟨N₁, fun N hNge => ?_⟩
    obtain ⟨hN, hdp, hsub, hsup, hlogbig⟩ := hN₁ N hNge
    have hlog16 : (16 : ℝ) ≤ Real.logb 2 (N : ℝ) := le_trans (le_max_right _ _) hlogbig
    have hlogCsq : (4 * (C : ℝ)) ^ (2 : ℕ) ≤ Real.logb 2 (N : ℝ) :=
      le_trans (le_max_left _ _) hlogbig
    have hll_pos : 0 < Real.logb 2 (Real.logb 2 (N : ℝ)) := by
      have : (4 : ℝ) ≤ Real.logb 2 (Real.logb 2 (N : ℝ)) := by
        calc (4 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (4 : ℕ)) := (logb_two_pow_nat 4).symm
          _ ≤ Real.logb 2 (Real.logb 2 (N : ℝ)) :=
              Real.logb_le_logb_of_le (by norm_num) (by positivity) (by norm_num; exact hlog16)
      linarith
    have hw_lo : Real.logb 2 (N : ℝ) ≤ (w N : ℝ) - Real.logb 2 (N : ℝ) := by
      have hceil : Real.logb 2 (N : ℝ) ≤ (Nat.ceil (Real.logb 2 (N : ℝ)) : ℝ) := Nat.le_ceil _
      dsimp [w]; push_cast; linarith
    have hw_hi : (w N : ℝ) ≤ 4 * Real.logb 2 (N : ℝ) := by
      have hlt : (Nat.ceil (Real.logb 2 (N : ℝ)) : ℝ) < Real.logb 2 (N : ℝ) + 1 :=
        Nat.ceil_lt_add_one (by linarith)
      dsimp [w]; push_cast; linarith
    have hCw_le : (C : ℝ) * (w N : ℝ) ≤ (Real.logb 2 (N : ℝ)) ^ (2 : ℕ) := by
      have hC_le : 4 * (C : ℝ) ≤ Real.logb 2 (N : ℝ) := by
        have hC1 : (1 : ℝ) ≤ 4 * (C : ℝ) := by
          have : (1 : ℝ) ≤ (C : ℝ) := by exact_mod_cast hC
          linarith
        nlinarith
      have h1 : (C : ℝ) * (w N : ℝ) ≤ (4 * (C : ℝ)) * Real.logb 2 (N : ℝ) := by nlinarith
      nlinarith
    have hlogCw_le : Real.logb 2 ((C : ℝ) * (w N : ℝ)) ≤ 2 * Real.logb 2 (Real.logb 2 (N : ℝ)) := by
      have hw_ge2 : (2 : ℝ) ≤ (w N : ℝ) := by linarith
      have hCw_pos : (0 : ℝ) < (C : ℝ) * (w N : ℝ) := by positivity
      calc Real.logb 2 ((C : ℝ) * (w N : ℝ))
          ≤ Real.logb 2 ((Real.logb 2 (N : ℝ)) ^ (2 : ℕ)) :=
            Real.logb_le_logb_of_le (by norm_num) hCw_pos hCw_le
        _ = 2 * Real.logb 2 (Real.logb 2 (N : ℝ)) := by rw [Real.logb_pow]; push_cast; ring
    have hlogCw_pos : 0 < Real.logb 2 ((C : ℝ) * (w N : ℝ)) := by
      have hCw_ge2 : (2 : ℝ) ≤ (C : ℝ) * (w N : ℝ) := by
        have h1 : (1 : ℝ) ≤ (C : ℝ) := by exact_mod_cast hC
        have h2 : (2 : ℝ) ≤ (w N : ℝ) := by linarith
        nlinarith
      have : (1 : ℝ) ≤ Real.logb 2 ((C : ℝ) * (w N : ℝ)) := by
        calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)).symm
          _ ≤ Real.logb 2 ((C : ℝ) * (w N : ℝ)) :=
              Real.logb_le_logb_of_le (by norm_num) (by norm_num) hCw_ge2
      linarith
    have hlogw_pos : 0 < Real.logb 2 (w N : ℝ) := by
      have : (1 : ℝ) ≤ Real.logb 2 (w N : ℝ) := by
        calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)).symm
          _ ≤ Real.logb 2 (w N : ℝ) :=
              Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by linarith)
      linarith
    have hleft : B' ≤ Real.logb 2 (N : ℝ) / Real.logb 2 (w N : ℝ) := by
      have hmul := (div_le_iff₀ (by linarith : 0 < Real.logb 2 (N : ℝ))).mp hsub
      rw [le_div_iff₀ hlogw_pos]
      have hB'pos : (0 : ℝ) < B' := by positivity
      have h2B' := mul_le_mul_of_nonneg_left hmul (by positivity : (0 : ℝ) ≤ 2 * B')
      have hcancel : 2 * B' * (1 / (2 * B') * Real.logb 2 (N : ℝ)) = Real.logb 2 (N : ℝ) := by
        field_simp [hB'pos.ne']
      nlinarith
    have hright : B' ≤ amqLogM N (w N) (δ N) / Real.logb 2 ((C : ℝ) * (w N : ℝ)) := by
      rw [le_div_iff₀ hlogCw_pos]
      unfold amqLogM
      simp only [not_le.mpr hdp, ↓reduceIte]
      apply le_min
      · have hlogw_le : Real.logb 2 (w N : ℝ) ≤ Real.logb 2 (N : ℝ) / (2 * B') := by
          have h1 := (div_le_iff₀ (by linarith : 0 < Real.logb 2 (N : ℝ))).mp hsub
          have h2 : 1 / (2 * B') * Real.logb 2 (N : ℝ) = Real.logb 2 (N : ℝ) / (2 * B') := by ring
          linarith
        have hlogCw_le2 : Real.logb 2 ((C : ℝ) * (w N : ℝ)) ≤ Real.logb 2 (N : ℝ) / B' := by
          have hll_le_lw : Real.logb 2 (Real.logb 2 (N : ℝ)) ≤ Real.logb 2 (w N : ℝ) :=
            Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)
          have h2eq : 2 * (Real.logb 2 (N : ℝ) / (2 * B')) = Real.logb 2 (N : ℝ) / B' := by
            have hB'pos : (0 : ℝ) < B' := by positivity
            field_simp [hB'pos.ne']
          linarith
        have hmul := mul_le_mul_of_nonneg_left hlogCw_le2 (by positivity : (0 : ℝ) ≤ B')
        have hcancel : B' * (Real.logb 2 (N : ℝ) / B') = Real.logb 2 (N : ℝ) := by
          field_simp [(by positivity : (0 : ℝ) < B').ne']
        linarith
      · have hmul := (le_div_iff₀ hll_pos).mp hsup
        nlinarith [show 0 ≤ B' by positivity]
    exact le_trans (le_max_left B 1) (le_min hleft hright)
  exact thm4a_amq_headroom_superconstant w (fun _ => C) δ hvalid hΨ T

/-! ## 8. Total Cell-Change Worst-Case Lookup Lower Bounds (Arbitrary `M_init`, Pure Insertions) -/

/-- Total per-operation cell-content changes (sum of Hamming distances between consecutive
memory states) along `seq` starting from `M`. -/
def cellChangesFrom {w S : ℕ} (D : MembershipStructure w S) (M : Mem w S) :
    List (Op w) → ℕ
  | [] => 0
  | σ :: rest =>
      let M' := (execTree M (D.tree σ)).1
      hammingDist M M' + cellChangesFrom D M' rest

private lemma cellChangesFrom_append {w S : ℕ} (D : MembershipStructure w S)
    (M : Mem w S) (s₁ s₂ : List (Op w)) :
    cellChangesFrom D M (s₁ ++ s₂) =
      cellChangesFrom D M s₁ + cellChangesFrom D (execSeqFrom D M ∅ s₁).1 s₂ := by
  induction s₁ generalizing M with
  | nil => simp [cellChangesFrom, execSeqFrom]
  | cons σ rest ih =>
      simp only [List.cons_append, cellChangesFrom, execSeqFrom]
      rw [ih (execTree M (D.tree σ)).1,
        execSeqFrom_mem_indep D (execTree M (D.tree σ)).1 (applyOp ∅ σ) ∅ rest,
        Nat.add_assoc]

private lemma hammingDist_le_cellChangesFrom {w S : ℕ} (D : MembershipStructure w S)
    (M : Mem w S) (X : Finset (Fin (2 ^ w))) (s : List (Op w)) :
    hammingDist M (execSeqFrom D M X s).1 ≤ cellChangesFrom D M s := by
  induction s generalizing M X with
  | nil => simp [cellChangesFrom, execSeqFrom, hammingDist]
  | cons σ rest ih =>
      simp only [execSeqFrom, cellChangesFrom]
      exact le_trans (hammingDist_triangle M (execTree M (D.tree σ)).1 _)
        (Nat.add_le_add_left (ih (execTree M (D.tree σ)).1 (applyOp X σ)) _)

private lemma execTree_embedTree_outside {w S S' : ℕ} (hS : S ≤ S')
    (M : Mem w S') (t : DecisionTree w S) (a' : Fin S') (ha' : S ≤ a'.1) :
    (execTree M (embedTree hS t)).1 a' = M a' := by
  induction t generalizing M with
  | halt y => rfl
  | read a next ih => exact ih (M (Fin.castLE hS a)) M
  | write a v next ih =>
      simp only [embedTree, execTree]
      rw [ih (updateMem M (Fin.castLE hS a) v)]
      have hne : a' ≠ Fin.castLE hS a := by
        intro h
        have hv := congrArg Fin.val h
        dsimp at hv
        omega
      simp [updateMem, hne]

private lemma hammingDist_embedTree {w S S' : ℕ} (hS : S ≤ S')
    (M : Mem w S') (t : DecisionTree w S) :
    hammingDist M (execTree M (embedTree hS t)).1 =
      hammingDist (restrictMem hS M) (execTree (restrictMem hS M) t).1 := by
  symm
  unfold hammingDist
  refine Finset.card_bij (fun (a : Fin S) _ => Fin.castLE hS a) ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    have h1 : (execTree M (embedTree hS t)).1 (Fin.castLE hS a) =
        (execTree (restrictMem hS M) t).1 a := congrFun (execTree_embedTree hS M t).1 a
    rw [h1]
    exact ha
  · intro a₁ _ a₂ _ h
    exact Fin.ext (by simpa using congrArg Fin.val h)
  · intro a' ha'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha'
    have hlt : a'.1 < S := by
      by_contra hge
      exact ha' (execTree_embedTree_outside hS M t a' (by omega)).symm
    refine ⟨⟨a'.1, hlt⟩, ?_, Fin.ext rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have h1 : (execTree M (embedTree hS t)).1 (Fin.castLE hS ⟨a'.1, hlt⟩) =
        (execTree (restrictMem hS M) t).1 ⟨a'.1, hlt⟩ :=
      congrFun (execTree_embedTree hS M t).1 ⟨a'.1, hlt⟩
    have hcast : Fin.castLE hS ⟨a'.1, hlt⟩ = a' := Fin.ext rfl
    rw [hcast] at h1
    rw [← h1]
    simpa [restrictMem, hcast] using ha'

theorem cellChangesFrom_embedStructure {w S S' : ℕ} (hS : S ≤ S')
    (D : MembershipStructure w S) (M : Mem w S') (s : List (Op w)) :
    cellChangesFrom (embedStructure hS D) M s = cellChangesFrom D (restrictMem hS M) s := by
  induction s generalizing M with
  | nil => rfl
  | cons σ rest ih =>
      change hammingDist M (execTree M (embedTree hS (D.tree σ))).1 +
          cellChangesFrom (embedStructure hS D) (execTree M (embedTree hS (D.tree σ))).1 rest =
        hammingDist (restrictMem hS M) (execTree (restrictMem hS M) (D.tree σ)).1 +
          cellChangesFrom D (execTree (restrictMem hS M) (D.tree σ)).1 rest
      rw [hammingDist_embedTree hS M (D.tree σ), ih, (execTree_embedTree hS M (D.tree σ)).1]

private def padMem {w S S' : ℕ} (_hS : S ≤ S') (M : Mem w S) : Mem w S' :=
  fun a' => if h : a'.1 < S then M ⟨a'.1, h⟩ else 0

private lemma restrictMem_padMem {w S S' : ℕ} (hS : S ≤ S') (M : Mem w S) :
    restrictMem hS (padMem hS M) = M := by
  funext a
  simp [restrictMem, padMem, a.2]

private def batchInserts {w : ℕ} (H : List (Batch w)) : List (Op w) :=
  H.flatten.map Op.insert

private lemma batchInserts_append {w : ℕ} (H₁ H₂ : List (Batch w)) :
    batchInserts (H₁ ++ H₂) = batchInserts H₁ ++ batchInserts H₂ := by
  simp [batchInserts]

private lemma flatten_length_eq_totalOps {w : ℕ} (H : List (Batch w)) :
    H.flatten.length = totalOps H := by
  induction H with
  | nil => rfl
  | cons b rest ih => simp [totalOps, ih]

private lemma flatten_valid_of_validBatchSeqFrom {w : ℕ}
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

private def stepCCAux {w S : ℕ} (D : MembershipStructure w S) :
    Mem w S → ℕ → List (Batch w) → Mem w S × ℕ
  | M, c, [] => (M, c)
  | M, _, b :: rest =>
      let ops := b.map Op.insert
      let M' := (execSeqFrom D M ∅ ops).1
      let c' := cellChangesFrom D M ops
      stepCCAux D M' c' rest

private lemma stepCCAux_append {w S : ℕ} (D : MembershipStructure w S)
    (M : Mem w S) (c : ℕ) (H₁ H₂ : List (Batch w)) :
    stepCCAux D M c (H₁ ++ H₂) =
      stepCCAux D (stepCCAux D M c H₁).1 (stepCCAux D M c H₁).2 H₂ := by
  induction H₁ generalizing M c with
  | nil => rfl
  | cons b rest ih => exact ih _ _

private lemma stepCCAux_mem {w S : ℕ} (D : MembershipStructure w S)
    (M : Mem w S) (c : ℕ) (H : List (Batch w)) :
    (stepCCAux D M c H).1 = (execSeqFrom D M ∅ (batchInserts H)).1 := by
  induction H generalizing M c with
  | nil => rfl
  | cons b rest ih =>
      simp only [stepCCAux, batchInserts, List.flatten_cons, List.map_append, execSeqFrom_append]
      rw [ih, execSeqFrom_mem_indep D _ (execSeqFrom D M ∅ (b.map Op.insert)).2.1 ∅]
      rfl

private lemma roTree_amq_valid_of_isDeltaValid' {w S N d : ℕ} {δ : ℝ}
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

/-- **Theorem 1(a) (Exact cell-change version, arbitrary `M_init`, pure insertions, no `C ≤ β`):**
Directly matches `PROOF.md` Theorem 1(a): if from an arbitrary initial memory `M_init` every
sequence of at most `N` distinct insertions leaves the structure `δ`-valid with every single
lookup making at most `d` probes, then some sequence of at most `N` distinct insertions causes
strictly more than `⌊β / (10^6 * 21^d)⌋ * N` cell-content changes in total. -/
theorem theorem1a_delta_amq_cell_changes
    (N w C d β : ℕ) (δ : ℝ)
    (hN : 16 ≤ N)
    (hw : Nat.ceil (Real.logb 2 (N : ℝ)) + 2 ≤ w)
    (hC : 1 ≤ C)
    (_hd : 1 ≤ d)
    (hδ : 0 ≤ δ)
    (hβ1 : 1000000 ≤ β)
    (hβw : w ≤ β)
    (hβ21 : 1000000 * 21 ^ d ≤ β)
    (hβN : β ^ depthExp d ≤ N)
    (hβU : (N : ℝ) * (C : ℝ) ^ d * (1 + δ * (2 : ℝ) ^ w / (N : ℝ)) *
      (β : ℝ) ^ depthExp d ≤ (2 : ℝ) ^ w)
    (D : MembershipStructure w (C * N))
    (M_init : Mem w (C * N))
    (hValid : ∀ ks : List (Fin (2 ^ w)), ks.Nodup → ks.length ≤ N →
      let M_end := (execSeqFrom D M_init ∅ (ks.map Op.insert)).1
      IsDeltaValid D δ M_end ks.toFinset ∧
      ∀ x : Fin (2 ^ w), (execTree M_end (D.tree (.lookup x))).2.2 ≤ d) :
    ∃ ks : List (Fin (2 ^ w)),
      ks.Nodup ∧ ks.length ≤ N ∧
      (β / (1000000 * 21 ^ d)) * N < cellChangesFrom D M_init (ks.map Op.insert) := by
  by_contra hAll
  push Not at hAll
  let T' : ℕ := β / (1000000 * 21 ^ d)
  have hT' : 1 ≤ T' := Nat.div_pos hβ21 (by positivity)
  have hβT : 1000000 * 21 ^ d * T' ≤ β := Nat.mul_div_le β (1000000 * 21 ^ d)
  have hΛ₀ : (1 : ℝ) ≤ 1 + δ * (2 : ℝ) ^ w / (N : ℝ) := by
    have : (0 : ℝ) ≤ δ * (2 : ℝ) ^ w / (N : ℝ) := by positivity
    linarith
  have hN'lo : (N : ℝ) / (β : ℝ) ≤ (N : ℝ) :=
    div_le_self (Nat.cast_nonneg N) (by exact_mod_cast (show 1 ≤ β by omega))
  let R : Fin (2 ^ w) → ROTree w (C * N) := fun x => extractROTree d (D.tree (.lookup x))
  let step : List (Batch w) → Mem w (C * N) × ℕ := fun H => stepCCAux D M_init 0 H
  have hM₀ : ((Finset.univ.filter fun x : Fin (2 ^ w) => (R x).eval M_init = true).card : ℝ) ≤
      (1 + δ * (2 : ℝ) ^ w / (N : ℝ)) * (N : ℝ) := by
    obtain ⟨hdv, hclean⟩ := hValid [] List.nodup_nil (by simp)
    exact (roTree_amq_valid_of_isDeltaValid' (by omega) (by simp) hdv hclean).2
  apply contradiction_of_clean_amq_player hN hw hC hT' hβ1 hβw hβT hΛ₀ hβN hβU
    (by omega) hN'lo le_rfl R (fun x => extractROTree_depth_le d (D.tree (.lookup x)))
    M_init step hM₀
  intro H hH
  refine ⟨?_, ?_, ?_⟩
  · intro i hi1 hi2
    have hv := IsValidBatchSeqFrom_prefix Finset.univ ∅ H i hH.2.2
    obtain ⟨hnd, _, hset⟩ := flatten_valid_of_validBatchSeqFrom Finset.univ ∅ (H.take i) hv
    rw [Finset.empty_union] at hset
    have hlen : (H.take i).flatten.length ≤ N := by
      rw [flatten_length_eq_totalOps]
      exact le_trans (totalOps_take_le H i) hH.2.1
    obtain ⟨hdv, hclean⟩ := hValid (H.take i).flatten hnd hlen
    have hmem : (step (H.take i)).1 =
        (execSeqFrom D M_init ∅ ((H.take i).flatten.map Op.insert)).1 :=
      stepCCAux_mem D M_init 0 (H.take i)
    rw [hmem, ← hset]
    have hcard : (H.take i).flatten.toFinset.card ≤ N :=
      le_trans (List.toFinset_card_le _) hlen
    exact roTree_amq_valid_of_isDeltaValid' (by omega) hcard hdv hclean
  · intro i hi1 hi2
    have hprev : (if i = 1 then M_init else (step (H.take (i - 1))).1) =
        (step (H.take (i - 1))).1 := by
      split_ifs with h
      · subst h; rfl
      · rfl
    rw [hprev]
    have htake : H.take i = H.take (i - 1) ++ [H[i - 1]] := by
      conv_lhs => rw [show i = (i - 1) + 1 by omega]
      exact List.take_succ_eq_append_getElem (by omega)
    rw [htake]
    change hammingDist (step (H.take (i - 1))).1
        (stepCCAux D M_init 0 (H.take (i - 1) ++ [H[i - 1]])).1 ≤
      (stepCCAux D M_init 0 (H.take (i - 1) ++ [H[i - 1]])).2
    rw [stepCCAux_append]
    exact hammingDist_le_cellChangesFrom D (step (H.take (i - 1))).1 ∅ (H[i - 1].map Op.insert)
  · have hsum : ∀ k : ℕ, k ≤ H.length →
        ∑ i ∈ Finset.range k, (step (H.take (i + 1))).2 =
          cellChangesFrom D M_init (batchInserts (H.take k)) := by
      intro k hk
      induction k with
      | zero => simp [batchInserts, cellChangesFrom]
      | succ k ih =>
          have htake : H.take (k + 1) = H.take k ++ [H[k]] :=
            List.take_succ_eq_append_getElem (by omega)
          rw [Finset.sum_range_succ, ih (by omega), htake, batchInserts_append,
            cellChangesFrom_append]
          congr 1
          change (stepCCAux D M_init 0 (H.take k ++ [H[k]])).2 = _
          rw [stepCCAux_append, stepCCAux_mem]
          simp [stepCCAux, batchInserts]
    have htot := hsum H.length le_rfl
    rw [List.take_length] at htot
    rw [htot]
    obtain ⟨hnd, _, _⟩ := flatten_valid_of_validBatchSeqFrom Finset.univ ∅ H hH.2.2
    have hlen : H.flatten.length ≤ N := by rw [flatten_length_eq_totalOps]; exact hH.2.1
    exact hAll H.flatten hnd hlen

/-- **Theorem 3(b) (Exact cell-change version, arbitrary `S ≤ N^c`, arbitrary `M_init`):**
Matches `PROOF.md` Theorem 3(b) literally: under `w(N) ≥ ((c - 1) * d + 1 + η) * log₂ N` and
`log₂(w(N)) / log₂ N → 0`, any deterministic exact membership structure in `S ≤ N^c` cells with
arbitrary initial memory `M_init` and worst-case `≤ d`-probe lookups must change cells more than
`N ^ (1 + min 1 η / (4 * depthExp d))` times on some sequence of at most `N` distinct insertions. -/
theorem thm3b_poly_space_sharp_d_probe_cell_changes
    (c : ℝ) (hc : 1 < c) (d : ℕ) (hd : 1 ≤ d) (η : ℝ) (hη : 0 < η)
    (w : ℕ → ℕ)
    (hw_lo : ∀ᶠ N : ℕ in Filter.atTop,
      ((c - 1) * (d : ℝ) + 1 + η) * Real.logb 2 (N : ℝ) ≤ (w N : ℝ))
    (hw_sub : Filter.Tendsto
      (fun N : ℕ => Real.logb 2 (w N : ℝ) / Real.logb 2 (N : ℝ)) Filter.atTop (nhds 0)) :
    ∃ N₀ : ℕ, 16 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ∀ S : ℕ, (S : ℝ) ≤ (N : ℝ) ^ c →
        ∀ D : MembershipStructure (w N) S,
          ∀ M_init : Mem (w N) S,
            (∀ ks : List (Fin (2 ^ w N)), ks.Nodup → ks.length ≤ N →
              let M_end := (execSeqFrom D M_init ∅ (ks.map Op.insert)).1
              IsDeltaValid D 0 M_end ks.toFinset ∧
              ∀ x : Fin (2 ^ w N), (execTree M_end (D.tree (.lookup x))).2.2 ≤ d) →
            ∃ ks : List (Fin (2 ^ w N)),
              ks.Nodup ∧ ks.length ≤ N ∧
              (N : ℝ) ^ (1 + min 1 η / (4 * (depthExp d : ℝ))) <
                (cellChangesFrom D M_init (ks.map Op.insert) : ℝ) := by
  set μ : ℝ := min 1 η
  have hμ_pos : 0 < μ := lt_min zero_lt_one hη
  have hE_pos : (0 : ℝ) < (depthExp d : ℝ) := by have := depthExp_pos d; positivity
  set γ : ℝ := μ / (2 * (depthExp d : ℝ))
  have hγ_pos : 0 < γ := by positivity
  have hγ2_pos : 0 < γ / 2 := by positivity
  have hη2_pos : 0 < η / 2 := by positivity
  have h1 : ∀ᶠ N : ℕ in Filter.atTop, (3 / η : ℝ) ≤ Real.logb 2 (N : ℝ) :=
    tendsto_logb_atTop_nat.eventually_ge_atTop (3 / η)
  have h2 : ∀ᶠ N : ℕ in Filter.atTop, Real.logb 2 (w N : ℝ) / Real.logb 2 (N : ℝ) ≤ γ / 2 :=
    (tendsto_order.mp hw_sub).2 (γ / 2) hγ2_pos |>.mono fun _ h => h.le
  have h3 : ∀ᶠ N : ℕ in Filter.atTop, (1000000 * (21 : ℝ) ^ d + 2 : ℝ) ≤ (N : ℝ) ^ γ :=
    (tendsto_rpow_atTop_nat hγ_pos).eventually_ge_atTop _
  have h4 : ∀ᶠ N : ℕ in Filter.atTop, (2 : ℝ) ^ d ≤ (N : ℝ) ^ (η / 2) :=
    (tendsto_rpow_atTop_nat hη2_pos).eventually_ge_atTop ((2 : ℝ) ^ d)
  have h5 : ∀ᶠ N : ℕ in Filter.atTop, 2 * (1000000 * (21 : ℝ) ^ d) + 2 ≤ (N : ℝ) ^ (γ / 2) :=
    (tendsto_rpow_atTop_nat hγ2_pos).eventually_ge_atTop _
  have hall : ∀ᶠ N : ℕ in Filter.atTop,
      16 ≤ N ∧
      ((c - 1) * (d : ℝ) + 1 + η) * Real.logb 2 (N : ℝ) ≤ (w N : ℝ) ∧
      (3 / η : ℝ) ≤ Real.logb 2 (N : ℝ) ∧
      Real.logb 2 (w N : ℝ) / Real.logb 2 (N : ℝ) ≤ γ / 2 ∧
      (1000000 * (21 : ℝ) ^ d + 2 : ℝ) ≤ (N : ℝ) ^ γ ∧
      (2 : ℝ) ^ d ≤ (N : ℝ) ^ (η / 2) ∧
      2 * (1000000 * (21 : ℝ) ^ d) + 2 ≤ (N : ℝ) ^ (γ / 2) := by
    filter_upwards [Filter.eventually_ge_atTop 16, hw_lo, h1, h2, h3, h4, h5]
      with N a b c1 d1 e1 f1 g1
    exact ⟨a, b, c1, d1, e1, f1, g1⟩
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp hall
  refine ⟨max 16 N₁, le_max_left _ _, fun N hNge S hS D M_init hValid => ?_⟩
  obtain ⟨hN, hwN, hlogN_ge, hsub, hNγ_big, h2d_le, hNγ2_big⟩ :=
    hN₁ N (le_trans (le_max_right _ _) hNge)
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hlogN_pos : 0 < Real.logb 2 (N : ℝ) := by
    have : (0 : ℝ) < 3 / η := by positivity
    linarith
  have hw_ceil : Nat.ceil (Real.logb 2 (N : ℝ)) + 2 ≤ w N := by
    apply ceil_logb_add_two_le_of_log_bound hN
    have hηlog : 3 ≤ η * Real.logb 2 (N : ℝ) := by
      have := (div_le_iff₀ hη).mp hlogN_ge
      linarith
    have hcd0 : 0 ≤ (c - 1) * (d : ℝ) * Real.logb 2 (N : ℝ) := by
      have : 0 ≤ c - 1 := by linarith
      positivity
    nlinarith
  let C : ℕ := S / N + 1
  obtain ⟨hC1, hSC, hC_le⟩ := space_factor_bound (show 1 ≤ N by omega) hc.le hS
  let β : ℕ := Nat.floor ((N : ℝ) ^ γ)
  have hβ_gt : (N : ℝ) ^ γ - 1 < (β : ℝ) := by
    linarith [Nat.lt_floor_add_one ((N : ℝ) ^ γ)]
  have hβ_le : (β : ℝ) ≤ (N : ℝ) ^ γ := Nat.floor_le (by positivity)
  have hβ21 : 1000000 * 21 ^ d ≤ β := by
    have : ((1000000 * 21 ^ d : ℕ) : ℝ) ≤ (β : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have hβ1 : 1000000 ≤ β := by
    have h21 : 1 ≤ 21 ^ d := Nat.one_le_pow _ _ (by omega)
    nlinarith
  have hNγ_split : (N : ℝ) ^ (γ / 2) * (N : ℝ) ^ (γ / 2) = (N : ℝ) ^ γ := by
    rw [← Real.rpow_add hNpos]; congr 1; ring
  have hNγ2_ge2 : (2 : ℝ) ≤ (N : ℝ) ^ (γ / 2) := by
    have : (1 : ℝ) ≤ (21 : ℝ) ^ d := one_le_pow₀ (by norm_num)
    linarith
  have hβw : w N ≤ β := by
    have hw_pos : (0 : ℝ) < (w N : ℝ) := by
      have : 2 ≤ w N := by omega
      exact_mod_cast (show 0 < w N by omega)
    have hlogw : Real.logb 2 (w N : ℝ) ≤ (γ / 2) * Real.logb 2 (N : ℝ) :=
      (div_le_iff₀ hlogN_pos).mp hsub
    have hr := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hlogw
    have hlhs : (2 : ℝ) ^ Real.logb 2 (w N : ℝ) = (w N : ℝ) :=
      Real.rpow_logb (by norm_num) (by norm_num) hw_pos
    have hrhs : (2 : ℝ) ^ ((γ / 2) * Real.logb 2 (N : ℝ)) = (N : ℝ) ^ (γ / 2) := by
      rw [mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_logb (by norm_num) (by norm_num) hNpos]
    rw [hlhs, hrhs] at hr
    have hle : (N : ℝ) ^ (γ / 2) ≤ (N : ℝ) ^ γ - 1 := by nlinarith
    have : (w N : ℝ) ≤ (β : ℝ) := by linarith
    exact_mod_cast this
  have hβ_pow_le : (β : ℝ) ^ depthExp d ≤ (N : ℝ) ^ (μ / 2) := by
    calc (β : ℝ) ^ depthExp d
        ≤ ((N : ℝ) ^ γ) ^ depthExp d := pow_le_pow_left₀ (Nat.cast_nonneg β) hβ_le _
      _ = (N : ℝ) ^ (γ * (depthExp d : ℝ)) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
      _ = (N : ℝ) ^ (μ / 2) := by congr 1; dsimp [γ]; field_simp [hE_pos.ne']
  have hβN : β ^ depthExp d ≤ N := by
    have h1 : (N : ℝ) ^ (μ / 2) ≤ (N : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by linarith [min_le_left 1 η])
    rw [Real.rpow_one] at h1
    have : ((β ^ depthExp d : ℕ) : ℝ) ≤ (N : ℝ) := by
      push_cast; exact le_trans hβ_pow_le h1
    exact_mod_cast this
  have hβU : (N : ℝ) * (C : ℝ) ^ d * (1 + (0 : ℝ) * (2 : ℝ) ^ (w N) / (N : ℝ)) *
      (β : ℝ) ^ depthExp d ≤ (2 : ℝ) ^ (w N) := by
    simp only [zero_mul, zero_div, add_zero, mul_one]
    have hCd : (C : ℝ) ^ d ≤ (2 : ℝ) ^ d * (N : ℝ) ^ ((c - 1) * (d : ℝ)) := by
      calc (C : ℝ) ^ d ≤ (2 * (N : ℝ) ^ (c - 1)) ^ d :=
              pow_le_pow_left₀ (Nat.cast_nonneg C) hC_le d
        _ = (2 : ℝ) ^ d * ((N : ℝ) ^ (c - 1)) ^ d := mul_pow _ _ _
        _ = (2 : ℝ) ^ d * (N : ℝ) ^ ((c - 1) * (d : ℝ)) := by
              rw [← Real.rpow_natCast ((N : ℝ) ^ (c - 1)), ← Real.rpow_mul hNpos.le]
    have hβ_η : (β : ℝ) ^ depthExp d ≤ (N : ℝ) ^ (η / 2) :=
      le_trans hβ_pow_le (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith [min_le_right 1 η]))
    have h2w : (N : ℝ) ^ ((c - 1) * (d : ℝ) + 1 + η) ≤ (2 : ℝ) ^ (w N) := by
      have hr := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hwN
      have hlhs : (2 : ℝ) ^ (((c - 1) * (d : ℝ) + 1 + η) * Real.logb 2 (N : ℝ)) =
          (N : ℝ) ^ ((c - 1) * (d : ℝ) + 1 + η) := by
        rw [mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          Real.rpow_logb (by norm_num) (by norm_num) hNpos]
      rw [hlhs, Real.rpow_natCast] at hr
      exact hr
    calc (N : ℝ) * (C : ℝ) ^ d * (β : ℝ) ^ depthExp d
        ≤ (N : ℝ) * ((2 : ℝ) ^ d * (N : ℝ) ^ ((c - 1) * (d : ℝ))) * (N : ℝ) ^ (η / 2) := by
          gcongr
      _ ≤ (N : ℝ) * ((N : ℝ) ^ (η / 2) * (N : ℝ) ^ ((c - 1) * (d : ℝ))) * (N : ℝ) ^ (η / 2) := by
          gcongr
      _ = (N : ℝ) ^ (1 : ℝ) * ((N : ℝ) ^ (η / 2) * (N : ℝ) ^ ((c - 1) * (d : ℝ))) *
            (N : ℝ) ^ (η / 2) := by rw [Real.rpow_one]
      _ = (N : ℝ) ^ ((c - 1) * (d : ℝ) + 1 + η) := by
          rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos, ← Real.rpow_add hNpos]
          congr 1; ring
      _ ≤ (2 : ℝ) ^ (w N) := h2w
  let D' := embedStructure hSC D
  let M' := padMem hSC M_init
  have hValid' : ∀ ks : List (Fin (2 ^ w N)), ks.Nodup → ks.length ≤ N →
      let M_end := (execSeqFrom D' M' ∅ (ks.map Op.insert)).1
      IsDeltaValid D' 0 M_end ks.toFinset ∧
      ∀ x : Fin (2 ^ w N), (execTree M_end (D'.tree (.lookup x))).2.2 ≤ d := by
    intro ks hnd hlen
    have hseq := (execSeqFrom_embedStructure hSC D M' ∅ (ks.map Op.insert)).1
    rw [restrictMem_padMem] at hseq
    obtain ⟨hdv, hclean⟩ := hValid ks hnd hlen
    refine ⟨?_, ?_⟩
    · rw [isDeltaValid_embedStructure, hseq]; exact hdv
    · intro x
      have ht := (execTree_embedTree hSC (execSeqFrom D' M' ∅ (ks.map Op.insert)).1
        (D.tree (.lookup x))).2
      rw [hseq] at ht
      change (execTree _ (embedTree hSC (D.tree (.lookup x)))).2.2 ≤ d
      rw [congrArg Prod.snd ht]
      exact hclean x
  obtain ⟨ks, hnd, hlen, hcc⟩ :=
    theorem1a_delta_amq_cell_changes N (w N) C d β 0 hN hw_ceil hC1 hd le_rfl hβ1 hβw hβ21
      hβN hβU D' M' hValid'
  rw [cellChangesFrom_embedStructure, restrictMem_padMem] at hcc
  refine ⟨ks, hnd, hlen, ?_⟩
  have hcc_r : ((β / (1000000 * 21 ^ d) : ℕ) : ℝ) * (N : ℝ) <
      (cellChangesFrom D M_init (ks.map Op.insert) : ℝ) := by
    have : (((β / (1000000 * 21 ^ d)) * N : ℕ) : ℝ) <
        (cellChangesFrom D M_init (ks.map Op.insert) : ℝ) := by exact_mod_cast hcc
    push_cast at this; exact this
  have hdiv_ge : (N : ℝ) ^ (γ / 2) ≤ ((β / (1000000 * 21 ^ d) : ℕ) : ℝ) := by
    set K : ℕ := 1000000 * 21 ^ d
    have hKpos : (0 : ℝ) < (K : ℝ) := by dsimp [K]; positivity
    have hdiv_nat : β < (β / K + 1) * K := by
      have h := Nat.lt_mul_div_succ β (show 0 < K by dsimp [K]; positivity)
      rwa [mul_comm] at h
    have hdiv_r : (β : ℝ) < (((β / K : ℕ) : ℝ) + 1) * (K : ℝ) := by
      have : (β : ℝ) < (((β / K + 1) * K : ℕ) : ℝ) := by exact_mod_cast hdiv_nat
      push_cast at this; exact this
    have hKbig : (N : ℝ) ^ (γ / 2) * (K : ℝ) + (K : ℝ) + 1 ≤ (N : ℝ) ^ γ := by
      rw [← hNγ_split]
      have hprod := mul_le_mul_of_nonneg_left hNγ2_big (by positivity : (0 : ℝ) ≤ (N : ℝ) ^ (γ / 2))
      have hK_le : (K : ℝ) + 1 ≤ (N : ℝ) ^ (γ / 2) * ((K : ℝ) + 2) := by
        have hm := mul_le_mul_of_nonneg_right hNγ2_ge2 (by positivity : (0 : ℝ) ≤ (K : ℝ) + 2)
        linarith
      have hK_eq : (K : ℝ) = 1000000 * (21 : ℝ) ^ d := by dsimp [K]; push_cast; rfl
      rw [← hK_eq] at hprod
      linarith
    nlinarith
  have hpow_eq : (N : ℝ) ^ (1 + min 1 η / (4 * (depthExp d : ℝ))) = (N : ℝ) ^ (γ / 2) * (N : ℝ) := by
    have h1 : (1 : ℝ) + min 1 η / (4 * (depthExp d : ℝ)) = γ / 2 + 1 := by
      dsimp [γ, μ]; ring
    rw [h1, Real.rpow_add hNpos, Real.rpow_one]
  rw [hpow_eq]
  have hmul := mul_le_mul_of_nonneg_right hdiv_ge (Nat.cast_nonneg N)
  linarith

/-- **Corollary 2(a) (Exact cell-change version, arbitrary `S ≤ N^(1 + ε)`, arbitrary `M_init`):**
Matches `PROOF.md` Corollary 2(a) literally. -/
theorem cor2a_superlinear_space_cell_changes
    (ε η : ℝ) (hε : 0 < ε) (hη : 0 < η) (hεη : ε < 1 - η) :
    let d : ℕ := Nat.floor ((1 - η) / ε)
    ∃ N₀ : ℕ, 16 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      let w : ℕ := 2 * Nat.ceil (Real.logb 2 (N : ℝ))
      ∀ S : ℕ, (S : ℝ) ≤ (N : ℝ) ^ (1 + ε) →
        ∀ D : MembershipStructure w S,
          ∀ M_init : Mem w S,
            (∀ ks : List (Fin (2 ^ w)), ks.Nodup → ks.length ≤ N →
              let M_end := (execSeqFrom D M_init ∅ (ks.map Op.insert)).1
              IsDeltaValid D 0 M_end ks.toFinset ∧
              ∀ x : Fin (2 ^ w), (execTree M_end (D.tree (.lookup x))).2.2 ≤ d) →
            ∃ ks : List (Fin (2 ^ w)),
              ks.Nodup ∧ ks.length ≤ N ∧
              (N : ℝ) ^ (1 + η / (4 * (depthExp d : ℝ))) <
                (cellChangesFrom D M_init (ks.map Op.insert) : ℝ) := by
  intro d
  have hd : 1 ≤ d := by
    apply Nat.le_floor
    rw [Nat.cast_one, one_le_div hε]
    linarith
  have hmin : min 1 η = η := min_eq_right (by linarith)
  have hw_lo : ∀ᶠ N : ℕ in Filter.atTop,
      (((1 + ε) - 1) * (d : ℝ) + 1 + η) * Real.logb 2 (N : ℝ) ≤
        ((2 * Nat.ceil (Real.logb 2 (N : ℝ)) : ℕ) : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 16] with N hN
    have hlog0 : 0 ≤ Real.logb 2 (N : ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ N by omega))
    have hd_le : (d : ℝ) ≤ (1 - η) / ε := Nat.floor_le (div_nonneg (by linarith) hε.le)
    have hεd : ε * (d : ℝ) ≤ 1 - η := (le_div_iff₀' hε).mp hd_le
    have hcoef : ((1 + ε) - 1) * (d : ℝ) + 1 + η ≤ 2 := by linarith
    have hceil : Real.logb 2 (N : ℝ) ≤ (Nat.ceil (Real.logb 2 (N : ℝ)) : ℝ) := Nat.le_ceil _
    push_cast
    nlinarith
  simpa [hmin] using
    thm3b_poly_space_sharp_d_probe_cell_changes (1 + ε) (by linarith) d hd η hη
      (fun N => 2 * Nat.ceil (Real.logb 2 (N : ℝ))) hw_lo two_ceil_logb_subpoly

/-! ## 9. Explicit Quantitative Bounds (Theorem 3(a), Corollary 2(c), Linear-Space AMQ) -/

/-- Exact-membership quantitative driver (mirrors `thm4a_amq_quantitative` at `δ = 0`, concluding
`¬ CorrectlyExecutesWithinAmortized` directly without requiring counterfactual `IsDeltaValid`). -/
private theorem exact_quantitative_core
    (N w C : ℕ)
    (hN : 16 ≤ N)
    (hw : Nat.ceil (Real.logb 2 (N : ℝ)) + 2 ≤ w)
    (hC : 1 ≤ C)
    (hw1 : 1000000 ≤ w)
    (hw7 : 10000000 * (Real.logb 2 (w : ℝ)) ^ 7 ≤ (w : ℝ))
    (hQ : (2 : ℝ) ^ (64 : ℕ) ≤
      min (Real.logb 2 (N : ℝ)) ((w : ℝ) - Real.logb 2 (N : ℝ)) / Real.logb 2 (w : ℝ))
    (hC_head : C = 1 ∨ 8 ≤ ((w : ℝ) - Real.logb 2 (N : ℝ)) / Real.logb 2 (C : ℝ))
    (D : MembershipStructure w (C * N)) :
    let M_log : ℝ := (w : ℝ) - Real.logb 2 (N : ℝ)
    let Q : ℝ := min (Real.logb 2 (N : ℝ)) M_log / Real.logb 2 (w : ℝ)
    let d₁ : ℕ := Nat.floor (Real.logb 2 (Real.logb 2 Q) - 3)
    let d₂ : ℕ := Nat.floor ((M_log / 2 - 1) / Real.logb 2 (C : ℝ))
    let d : ℕ := if C = 1 then d₁ else min d₁ d₂
    ∃ seq : List (Op w),
      IsValidSeq N w seq ∧
      IsDeleteFreeDistinct seq ∧
      N ≤ seq.length ∧ seq.length ≤ 2 * N ∧
      ¬ CorrectlyExecutesWithinAmortized D seq (((d - 1 : ℕ) : ℝ) / 2) := by
  intro M_log Q d₁ d₂ d
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hw_ge2 : (2 : ℝ) ≤ (w : ℝ) := by exact_mod_cast (show 2 ≤ w by omega)
  have hw_pos : (0 : ℝ) < (w : ℝ) := by linarith
  have hlogw_ge1 : (1 : ℝ) ≤ Real.logb 2 (w : ℝ) := by
    calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)).symm
      _ ≤ Real.logb 2 (w : ℝ) := Real.logb_le_logb_of_le (by norm_num) (by norm_num) hw_ge2
  have hlogw_pos : 0 < Real.logb 2 (w : ℝ) := by linarith
  have hQ_pos : 0 < Q := lt_of_lt_of_le (by positivity) hQ
  have hlogQ_ge64 : (64 : ℝ) ≤ Real.logb 2 Q := by
    calc (64 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (64 : ℕ)) := (logb_two_pow_nat 64).symm
      _ ≤ Real.logb 2 Q := Real.logb_le_logb_of_le (by norm_num) (by positivity) hQ
  have hllQ_ge6 : (6 : ℝ) ≤ Real.logb 2 (Real.logb 2 Q) := by
    calc (6 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (6 : ℕ)) := (logb_two_pow_nat 6).symm
      _ ≤ Real.logb 2 (Real.logb 2 Q) :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity) (by norm_num; exact hlogQ_ge64)
  have hd₁_ge3 : 3 ≤ d₁ := Nat.le_floor (by push_cast; linarith)
  have hM_ge : (2 : ℝ) ^ (64 : ℕ) ≤ M_log := by
    have h1 : Q * Real.logb 2 (w : ℝ) ≤ M_log :=
      le_trans (le_of_eq (div_mul_cancel₀ _ hlogw_pos.ne')) (min_le_right _ _)
    have h2 : (2 : ℝ) ^ (64 : ℕ) * 1 ≤ Q * Real.logb 2 (w : ℝ) :=
      mul_le_mul hQ hlogw_ge1 (by norm_num) (by positivity)
    linarith
  have hd_ge3 : 3 ≤ d := by
    dsimp [d]
    split_ifs with hC1
    · exact hd₁_ge3
    · apply le_min hd₁_ge3
      have hC_ge2 : 2 ≤ C := by omega
      have hlogC_ge1 : (1 : ℝ) ≤ Real.logb 2 (C : ℝ) := by
        calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)).symm
          _ ≤ Real.logb 2 (C : ℝ) :=
              Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hC_ge2)
      have hC_rat : 8 ≤ M_log / Real.logb 2 (C : ℝ) := hC_head.resolve_left hC1
      apply Nat.le_floor
      have hdiv1 : 1 / Real.logb 2 (C : ℝ) ≤ 1 := div_le_one_of_le₀ hlogC_ge1 (by linarith)
      have hsub_eq : (M_log / 2 - 1) / Real.logb 2 (C : ℝ) =
          (1 / 2 : ℝ) * (M_log / Real.logb 2 (C : ℝ)) - 1 / Real.logb 2 (C : ℝ) := by ring
      push_cast; linarith
  have hd_le_d₁ : d ≤ d₁ := by dsimp [d]; split_ifs <;> [exact le_rfl; exact min_le_left _ _]
  have hd_le_llQ : ((d + 3 : ℕ) : ℝ) ≤ Real.logb 2 (Real.logb 2 Q) := by
    have h1 : (d : ℝ) ≤ (d₁ : ℝ) := by exact_mod_cast hd_le_d₁
    have h2 : (d₁ : ℝ) ≤ Real.logb 2 (Real.logb 2 Q) - 3 := Nat.floor_le (by linarith)
    push_cast; linarith
  have h8pow_le : ((8 * 2 ^ d : ℕ) : ℝ) ≤ Real.logb 2 Q := by
    have hr := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hd_le_llQ
    have hlhs : (2 : ℝ) ^ ((d + 3 : ℕ) : ℝ) = ((8 * 2 ^ d : ℕ) : ℝ) := by
      rw [Real.rpow_natCast, pow_add]; norm_num; ring
    have hrhs : (2 : ℝ) ^ Real.logb 2 (Real.logb 2 Q) = Real.logb 2 Q :=
      Real.rpow_logb (by norm_num) (by norm_num) (by linarith)
    rwa [hlhs, hrhs] at hr
  have h2E_le_Q : (2 * depthExp d : ℝ) ≤ Q := by
    have h7_le : ((7 * 2 ^ d + 1 : ℕ) : ℝ) ≤ Real.logb 2 Q := by
      have : 7 * 2 ^ d + 1 ≤ 8 * 2 ^ d := by
        have := Nat.one_le_two_pow (n := d); omega
      exact le_trans (by exact_mod_cast this) h8pow_le
    have hr := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) h7_le
    have hlhs : (2 : ℝ) ^ ((7 * 2 ^ d + 1 : ℕ) : ℝ) = ((2 * 128 ^ (2 ^ d) : ℕ) : ℝ) := by
      rw [Real.rpow_natCast]
      have hnat : 2 ^ (7 * 2 ^ d + 1) = 2 * 128 ^ (2 ^ d) := by
        rw [pow_succ', pow_mul]; norm_num
      exact_mod_cast hnat
    have hrhs : (2 : ℝ) ^ Real.logb 2 Q = Q :=
      Real.rpow_logb (by norm_num) (by norm_num) hQ_pos
    rw [hlhs, hrhs] at hr
    have hd2 : 2 * depthExp d ≤ 2 * 128 ^ (2 ^ d) :=
      Nat.mul_le_mul_left 2 (depthExp_le_thm d)
    have hcast : (2 * depthExp d : ℝ) = ((2 * depthExp d : ℕ) : ℝ) := by push_cast; rfl
    rw [hcast]
    exact le_trans (by exact_mod_cast hd2) hr
  have hEmul : (depthExp d : ℝ) * Real.logb 2 (w : ℝ) ≤
      min (Real.logb 2 (N : ℝ)) M_log / 2 := by
    have h1 : (depthExp d : ℝ) ≤ Q / 2 := by linarith
    have h2 := mul_le_mul_of_nonneg_right h1 hlogw_pos.le
    have hEq : Q / 2 * Real.logb 2 (w : ℝ) = min (Real.logb 2 (N : ℝ)) M_log / 2 := by
      dsimp [Q]; field_simp [hlogw_pos.ne']
    linarith
  have hβN : w ^ depthExp d ≤ N := by
    have hlogN0 : 0 ≤ Real.logb 2 (N : ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ N by omega))
    have h1 : (depthExp d : ℝ) * Real.logb 2 (w : ℝ) ≤ Real.logb 2 (N : ℝ) := by
      have hm := min_le_left (Real.logb 2 (N : ℝ)) M_log
      linarith
    have hr := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) h1
    have hlhs : (2 : ℝ) ^ ((depthExp d : ℝ) * Real.logb 2 (w : ℝ)) =
        ((w ^ depthExp d : ℕ) : ℝ) := by
      rw [mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_logb (by norm_num) (by norm_num) hw_pos, Real.rpow_natCast]
      push_cast; rfl
    have hrhs : (2 : ℝ) ^ Real.logb 2 (N : ℝ) = (N : ℝ) :=
      Real.rpow_logb (by norm_num) (by norm_num) hNpos
    rw [hlhs, hrhs] at hr
    exact_mod_cast hr
  have hβU : (N : ℝ) * (C : ℝ) ^ d * (w : ℝ) ^ depthExp d ≤ (2 : ℝ) ^ w := by
    have hM4 : (4 : ℝ) ≤ M_log := le_trans (by norm_num) hM_ge
    have hdC : (d : ℝ) * Real.logb 2 (C : ℝ) ≤ M_log / 2 := by
      by_cases hC1 : C = 1
      · rw [hC1, Nat.cast_one, Real.logb_one, mul_zero]; linarith
      · have hC_ge2 : 2 ≤ C := by omega
        have hlogC_pos : 0 < Real.logb 2 (C : ℝ) := by
          have : (1 : ℝ) ≤ Real.logb 2 (C : ℝ) := by
            calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)).symm
              _ ≤ Real.logb 2 (C : ℝ) :=
                  Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hC_ge2)
          linarith
        have hd_le_d₂ : d ≤ d₂ := by dsimp [d]; simp [hC1]
        have hd₂_le : (d₂ : ℝ) ≤ (M_log / 2 - 1) / Real.logb 2 (C : ℝ) :=
          Nat.floor_le (div_nonneg (by linarith) hlogC_pos.le)
        have h1 : (d : ℝ) ≤ (M_log / 2 - 1) / Real.logb 2 (C : ℝ) :=
          le_trans (by exact_mod_cast hd_le_d₂) hd₂_le
        have h2 := (le_div_iff₀ hlogC_pos).mp h1
        linarith
    have hsum : Real.logb 2 (N : ℝ) + (d : ℝ) * Real.logb 2 (C : ℝ) +
        (depthExp d : ℝ) * Real.logb 2 (w : ℝ) ≤ (w : ℝ) := by
      have hm := min_le_right (Real.logb 2 (N : ℝ)) M_log
      dsimp [M_log] at hm hdC ⊢
      linarith
    have hr := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hsum
    have hCpos : (0 : ℝ) < (C : ℝ) := by positivity
    have hlhs : (2 : ℝ) ^ (Real.logb 2 (N : ℝ) + (d : ℝ) * Real.logb 2 (C : ℝ) +
          (depthExp d : ℝ) * Real.logb 2 (w : ℝ)) =
        (N : ℝ) * (C : ℝ) ^ d * (w : ℝ) ^ depthExp d := by
      rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        Real.rpow_logb (by norm_num) (by norm_num) hNpos,
        mul_comm (d : ℝ), Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_logb (by norm_num) (by norm_num) hCpos, Real.rpow_natCast,
        mul_comm (depthExp d : ℝ), Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_logb (by norm_num) (by norm_num) hw_pos, Real.rpow_natCast]
    rw [hlhs, Real.rpow_natCast] at hr
    exact hr
  let t : ℝ := ((d - 1 : ℕ) : ℝ) / 2
  have ht0 : 0 ≤ t := by positivity
  have hfl : Nat.floor (2 * t) + 1 = d := by
    have h2t : 2 * t = ((d - 1 : ℕ) : ℝ) := by dsimp [t]; ring
    rw [h2t, Nat.floor_natCast]; omega
  have hQ_le_w : Q ≤ (w : ℝ) := by
    have hlogN0 : 0 ≤ Real.logb 2 (N : ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ N by omega))
    have hnum_le : min (Real.logb 2 (N : ℝ)) M_log ≤ (w : ℝ) := by
      have hm := min_le_right (Real.logb 2 (N : ℝ)) M_log
      dsimp [M_log] at hm; linarith
    have hnum_nonneg : 0 ≤ min (Real.logb 2 (N : ℝ)) M_log := by
      have : 0 ≤ Q * Real.logb 2 (w : ℝ) := by positivity
      have hEq : Q * Real.logb 2 (w : ℝ) = min (Real.logb 2 (N : ℝ)) M_log :=
        div_mul_cancel₀ _ hlogw_pos.ne'
      linarith
    calc Q = min (Real.logb 2 (N : ℝ)) M_log / Real.logb 2 (w : ℝ) := rfl
      _ ≤ min (Real.logb 2 (N : ℝ)) M_log / 1 :=
          div_le_div_of_nonneg_left hnum_nonneg (by norm_num) hlogw_ge1
      _ ≤ (w : ℝ) := by simpa using hnum_le
  have htu : t ≤ (w : ℝ) / (10000000 * ((Nat.floor (2 * t) + 2 : ℕ) : ℝ) *
      (21 : ℝ) ^ (Nat.floor (2 * t) + 1)) - 2 := by
    have hfl2 : Nat.floor (2 * t) + 2 = d + 1 := by omega
    rw [hfl, hfl2]
    have hden_pos : (0 : ℝ) < 10000000 * ((d + 1 : ℕ) : ℝ) * (21 : ℝ) ^ d := by positivity
    rw [le_sub_iff_add_le, le_div_iff₀ hden_pos]
    have h2d_le_logw : ((2 ^ d : ℕ) : ℝ) ≤ Real.logb 2 (w : ℝ) := by
      have h1 : ((2 ^ d : ℕ) : ℝ) ≤ ((8 * 2 ^ d : ℕ) : ℝ) := by
        exact_mod_cast (show 2 ^ d ≤ 8 * 2 ^ d by omega)
      have h2 : Real.logb 2 Q ≤ Real.logb 2 (w : ℝ) :=
        Real.logb_le_logb_of_le (by norm_num) hQ_pos hQ_le_w
      exact le_trans (le_trans h1 h8pow_le) h2
    have h128d_le : ((128 ^ d : ℕ) : ℝ) ≤ (Real.logb 2 (w : ℝ)) ^ 7 := by
      have hp := pow_le_pow_left₀ (Nat.cast_nonneg (2 ^ d)) h2d_le_logw 7
      have heq : (2 ^ d) ^ 7 = 128 ^ d := by rw [← pow_mul, mul_comm d 7, pow_mul]; norm_num
      have hcast : (((2 ^ d : ℕ) : ℝ) ^ 7) = ((128 ^ d : ℕ) : ℝ) := by
        rw [← heq]; push_cast; rfl
      linarith
    have ht2_le : t + 2 ≤ ((d + 2 : ℕ) : ℝ) := by
      dsimp [t]
      have : ((d - 1 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.sub_le d 1
      push_cast; linarith
    have hnat := d_mul_21_pow_le_128_pow d (by omega)
    have hnat_r : ((d + 1 : ℕ) : ℝ) * ((d + 2 : ℕ) : ℝ) * (21 : ℝ) ^ d ≤ ((128 ^ d : ℕ) : ℝ) := by
      exact_mod_cast hnat
    calc (t + 2) * (10000000 * ((d + 1 : ℕ) : ℝ) * (21 : ℝ) ^ d)
        ≤ ((d + 2 : ℕ) : ℝ) * (10000000 * ((d + 1 : ℕ) : ℝ) * (21 : ℝ) ^ d) := by gcongr
      _ = 10000000 * (((d + 1 : ℕ) : ℝ) * ((d + 2 : ℕ) : ℝ) * (21 : ℝ) ^ d) := by ring
      _ ≤ 10000000 * ((128 ^ d : ℕ) : ℝ) := by gcongr
      _ ≤ 10000000 * (Real.logb 2 (w : ℝ)) ^ 7 := by gcongr
      _ ≤ (w : ℝ) := hw7
  obtain ⟨seq, hval, hdf, hlo, hhi, hbad⟩ :=
    asymmetric_amortized_query_thm N w C w t t hN hw hC ht0 hw1 le_rfl
      (by rwa [hfl]) (by rwa [hfl]) ht0 htu D
  refine ⟨seq, hval, hdf, hlo, hhi, fun hc => hbad ?_⟩
  refine ⟨hc.1, ?_⟩
  have hlen : (seq.length : ℝ) = (numInserts seq : ℝ) + (numLookups seq : ℝ) := by
    exact_mod_cast (numInserts_add_numLookups_of_df ∅ seq hdf).symm
  have hcost := hc.2
  rw [hlen] at hcost
  dsimp [t] at hcost ⊢
  linarith

/-- **Theorem 3(a) (Explicit quantitative polynomial-space lower bound, arbitrary `S ≤ N^c`):**
Matches `PROOF.md` Theorem 3(a): for any `c > 1`, whenever `Q = min(log₂ N, w - log₂ N) / log₂ w ≥ 2^64`,
`w ≥ 10^6`, `10^7 (log₂ w)^7 ≤ w`, and `(w - log₂ N) / ((c - 1) * log₂ N + 1) ≥ 8`, every
deterministic exact membership structure using `S ≤ N^c` cells fails amortized cost
`min((1/2) log₂ log₂ Q - 5/2, (1/4) (w - log₂ N) / ((c - 1) log₂ N + 1) - 3/2)`. -/
theorem thm3a_poly_space_quantitative
    (c : ℝ) (hc : 1 < c) (N w S : ℕ)
    (hN : 16 ≤ N)
    (hw : Nat.ceil (Real.logb 2 (N : ℝ)) + 2 ≤ w)
    (hw1 : 1000000 ≤ w)
    (hw7 : 10000000 * (Real.logb 2 (w : ℝ)) ^ 7 ≤ (w : ℝ))
    (hS : (S : ℝ) ≤ (N : ℝ) ^ c)
    (hQ : (2 : ℝ) ^ (64 : ℕ) ≤
      min (Real.logb 2 (N : ℝ)) ((w : ℝ) - Real.logb 2 (N : ℝ)) / Real.logb 2 (w : ℝ))
    (hRatio : 8 ≤ ((w : ℝ) - Real.logb 2 (N : ℝ)) / ((c - 1) * Real.logb 2 (N : ℝ) + 1))
    (D : MembershipStructure w S) :
    let Q : ℝ := min (Real.logb 2 (N : ℝ)) ((w : ℝ) - Real.logb 2 (N : ℝ)) / Real.logb 2 (w : ℝ)
    ∃ seq : List (Op w),
      IsValidSeq N w seq ∧
      IsDeleteFreeDistinct seq ∧
      N ≤ seq.length ∧ seq.length ≤ 2 * N ∧
      ¬ CorrectlyExecutesWithinAmortized D seq
        (min ((1 / 2 : ℝ) * Real.logb 2 (Real.logb 2 Q) - 5 / 2)
             ((1 / 4 : ℝ) * (((w : ℝ) - Real.logb 2 (N : ℝ)) /
               ((c - 1) * Real.logb 2 (N : ℝ) + 1)) - 3 / 2)) := by
  intro Q
  let C : ℕ := S / N + 1
  obtain ⟨hC1, hSC, hC_le⟩ := space_factor_bound (show 1 ≤ N by omega) hc.le hS
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hCpos : (0 : ℝ) < (C : ℝ) := by positivity
  have hlogN_nonneg : 0 ≤ Real.logb 2 (N : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ N by omega))
  have hden_pos : 0 < (c - 1) * Real.logb 2 (N : ℝ) + 1 := by
    have : 0 ≤ (c - 1) * Real.logb 2 (N : ℝ) := mul_nonneg (by linarith) hlogN_nonneg
    linarith
  have hlogC_le : Real.logb 2 (C : ℝ) ≤ (c - 1) * Real.logb 2 (N : ℝ) + 1 := by
    calc Real.logb 2 (C : ℝ)
        ≤ Real.logb 2 (2 * (N : ℝ) ^ (c - 1)) :=
          Real.logb_le_logb_of_le (by norm_num) hCpos hC_le
      _ = Real.logb 2 2 + Real.logb 2 ((N : ℝ) ^ (c - 1)) :=
          Real.logb_mul (by norm_num) (by positivity)
      _ = 1 + (c - 1) * Real.logb 2 (N : ℝ) := by
          rw [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), Real.logb_rpow_eq_mul_logb_of_pos hNpos]
      _ = (c - 1) * Real.logb 2 (N : ℝ) + 1 := by ring
  have hM_nonneg : 0 ≤ (w : ℝ) - Real.logb 2 (N : ℝ) := by
    have := (le_div_iff₀ hden_pos).mp hRatio
    linarith
  have hC_head : C = 1 ∨ 8 ≤ ((w : ℝ) - Real.logb 2 (N : ℝ)) / Real.logb 2 (C : ℝ) := by
    by_cases hCeq : C = 1
    · exact Or.inl hCeq
    · right
      have hC_ge2 : 2 ≤ C := by omega
      have hlogC_pos : 0 < Real.logb 2 (C : ℝ) := by
        have : (1 : ℝ) ≤ Real.logb 2 (C : ℝ) := by
          calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)).symm
            _ ≤ Real.logb 2 (C : ℝ) :=
                Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hC_ge2)
        linarith
      exact le_trans hRatio (div_le_div_of_nonneg_left hM_nonneg hlogC_pos hlogC_le)
  obtain ⟨seq, hval, hdf, hlo, hhi, hbad⟩ :=
    exact_quantitative_core N w C hN hw hC1 hw1 hw7 hQ hC_head (embedStructure hSC D)
  rw [correctlyExecutesWithinAmortized_embedStructure] at hbad
  refine ⟨seq, hval, hdf, hlo, hhi, fun hc_am => hbad ⟨hc_am.1, le_trans hc_am.2 ?_⟩⟩
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  let M_log : ℝ := (w : ℝ) - Real.logb 2 (N : ℝ)
  let d₁ : ℕ := Nat.floor (Real.logb 2 (Real.logb 2 Q) - 3)
  let d₂ : ℕ := Nat.floor ((M_log / 2 - 1) / Real.logb 2 (C : ℝ))
  let d : ℕ := if C = 1 then d₁ else min d₁ d₂
  have hQ_pos : 0 < Q := lt_of_lt_of_le (by positivity) hQ
  have hlogQ_ge64 : (64 : ℝ) ≤ Real.logb 2 Q := by
    calc (64 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (64 : ℕ)) := (logb_two_pow_nat 64).symm
      _ ≤ Real.logb 2 Q := Real.logb_le_logb_of_le (by norm_num) (by positivity) hQ
  have hllQ_ge6 : (6 : ℝ) ≤ Real.logb 2 (Real.logb 2 Q) := by
    calc (6 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (6 : ℕ)) := (logb_two_pow_nat 6).symm
      _ ≤ Real.logb 2 (Real.logb 2 Q) :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity) (by norm_num; exact hlogQ_ge64)
  have hd₁_ge3 : 3 ≤ d₁ := Nat.le_floor (by push_cast; linarith)
  have hd₁_lb : (1 / 2 : ℝ) * Real.logb 2 (Real.logb 2 Q) - 5 / 2 ≤ ((d₁ - 1 : ℕ) : ℝ) / 2 := by
    have hlt := Nat.lt_floor_add_one (Real.logb 2 (Real.logb 2 Q) - 3)
    have hsub : ((d₁ - 1 : ℕ) : ℝ) = (d₁ : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ d₁), Nat.cast_one]
    rw [hsub]
    dsimp [d₁] at hlt ⊢
    linarith
  change min ((1 / 2 : ℝ) * Real.logb 2 (Real.logb 2 Q) - 5 / 2)
      ((1 / 4 : ℝ) * (M_log / ((c - 1) * Real.logb 2 (N : ℝ) + 1)) - 3 / 2) ≤
    ((d - 1 : ℕ) : ℝ) / 2
  by_cases hCeq : C = 1
  · have hd_eq : d = d₁ := by dsimp [d]; simp [hCeq]
    rw [hd_eq]
    exact le_trans (min_le_left _ _) hd₁_lb
  · have hd_eq : d = min d₁ d₂ := by dsimp [d]; simp [hCeq]
    rw [hd_eq]
    have hC_ge2 : 2 ≤ C := by omega
    have hlogC_ge1 : (1 : ℝ) ≤ Real.logb 2 (C : ℝ) := by
      calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)).symm
        _ ≤ Real.logb 2 (C : ℝ) :=
            Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hC_ge2)
    have hC_rat : 8 ≤ M_log / Real.logb 2 (C : ℝ) := hC_head.resolve_left hCeq
    have hd₂_ge3 : 3 ≤ d₂ := by
      apply Nat.le_floor
      have hdiv1 : 1 / Real.logb 2 (C : ℝ) ≤ 1 := div_le_one_of_le₀ hlogC_ge1 (by linarith)
      have hsub_eq : (M_log / 2 - 1) / Real.logb 2 (C : ℝ) =
          (1 / 2 : ℝ) * (M_log / Real.logb 2 (C : ℝ)) - 1 / Real.logb 2 (C : ℝ) := by ring
      push_cast; linarith
    have hd₂_lb : (1 / 4 : ℝ) * (M_log / ((c - 1) * Real.logb 2 (N : ℝ) + 1)) - 3 / 2 ≤
        ((d₂ - 1 : ℕ) : ℝ) / 2 := by
      have hlt := Nat.lt_floor_add_one ((M_log / 2 - 1) / Real.logb 2 (C : ℝ))
      have hdiv1 : 1 / Real.logb 2 (C : ℝ) ≤ 1 := div_le_one_of_le₀ hlogC_ge1 (by linarith)
      have hrat_le : M_log / ((c - 1) * Real.logb 2 (N : ℝ) + 1) ≤ M_log / Real.logb 2 (C : ℝ) :=
        div_le_div_of_nonneg_left hM_nonneg (by linarith) hlogC_le
      have hsub_eq : (M_log / 2 - 1) / Real.logb 2 (C : ℝ) =
          (1 / 2 : ℝ) * (M_log / Real.logb 2 (C : ℝ)) - 1 / Real.logb 2 (C : ℝ) := by ring
      have hsub : ((d₂ - 1 : ℕ) : ℝ) = (d₂ : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ d₂), Nat.cast_one]
      rw [hsub]
      dsimp [d₂] at hlt ⊢
      linarith
    rcases le_total d₁ d₂ with hle | hle
    · rw [min_eq_left hle]; exact le_trans (min_le_left _ _) hd₁_lb
    · rw [min_eq_right hle]; exact le_trans (min_le_right _ _) hd₂_lb

private lemma logb_logb_le_eight_sqrt {Q : ℝ} (hQ : (2 : ℝ) ^ (64 : ℕ) ≤ Q) :
    Real.logb 2 (Real.logb 2 Q) ≤ 8 * Real.sqrt Q := by
  have hQpos : 0 < Q := lt_of_lt_of_le (by positivity) hQ
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by linarith [four_thirds_lt_two_mul_log_two]
  have hlogQ_ge64 : (64 : ℝ) ≤ Real.logb 2 Q := by
    calc (64 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (64 : ℕ)) := (logb_two_pow_nat 64).symm
      _ ≤ Real.logb 2 Q := Real.logb_le_logb_of_le (by norm_num) (by positivity) hQ
  have h1 : Real.logb 2 (Real.logb 2 Q) ≤ 2 * Real.logb 2 Q := by
    rw [Real.logb, div_le_iff₀ hlog2_pos]
    have hln := Real.log_le_sub_one_of_pos (by linarith : 0 < Real.logb 2 Q)
    have hm := mul_le_mul_of_nonneg_left hlog2_gt.le (by linarith : 0 ≤ 2 * Real.logb 2 Q)
    linarith
  have h2 : Real.logb 2 Q ≤ 4 * Real.sqrt Q := by
    have hsq : Real.sqrt Q ^ 2 = Q := Real.sq_sqrt hQpos.le
    have hln : Real.log Q ≤ 2 * Real.sqrt Q := by
      conv_lhs => rw [← hsq]
      rw [Real.log_pow]; push_cast
      linarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hQpos)]
    rw [Real.logb, div_le_iff₀ hlog2_pos]
    have hm := mul_le_mul_of_nonneg_left hlog2_gt.le (by positivity : 0 ≤ 4 * Real.sqrt Q)
    linarith
  linarith

private lemma cor2c_min_le {logN logw wN ε : ℝ}
    (hε : 0 < ε) (hlogN_pos : 0 < logN) (hlogw_ge1 : 1 ≤ logw)
    (hw_sub : logN ≤ wN - logN) (hQ : (2 : ℝ) ^ (64 : ℕ) ≤ logN / logw) :
    min ((1 / 2 : ℝ) * Real.logb 2 (Real.logb 2 (logN / logw)) - 5 / 2)
        (1 / (8 * ε) - 3 / 2) ≤
      min ((1 / 2 : ℝ) * Real.logb 2 (Real.logb 2 (logN / logw)) - 5 / 2)
          ((1 / 4 : ℝ) * ((wN - logN) / (ε * logN + 1)) - 3 / 2) := by
  set QN : ℝ := logN / logw
  apply le_min (min_le_left _ _)
  by_cases hεlog : 1 ≤ ε * logN
  · apply le_trans (min_le_right _ _)
    have hden_le : ε * logN + 1 ≤ 2 * (ε * logN) := by linarith
    have hfrac : 1 / (2 * ε) ≤ (wN - logN) / (ε * logN + 1) := by
      have h1 : 1 / (2 * ε) = logN / (2 * (ε * logN)) := by
        field_simp [hε.ne', hlogN_pos.ne']
      rw [h1]
      calc logN / (2 * (ε * logN))
          ≤ logN / (ε * logN + 1) :=
            div_le_div_of_nonneg_left hlogN_pos.le (by positivity) hden_le
        _ ≤ (wN - logN) / (ε * logN + 1) :=
            div_le_div_of_nonneg_right hw_sub (by positivity)
    have h8eq : (1 / 4 : ℝ) * (1 / (2 * ε)) = 1 / (8 * ε) := by ring
    linarith
  · push Not at hεlog
    apply le_trans (min_le_left _ _)
    have hden_lt : ε * logN + 1 ≤ 2 := by linarith
    have hfrac : logN / 2 ≤ (wN - logN) / (ε * logN + 1) := by
      calc logN / 2
          ≤ logN / (ε * logN + 1) :=
            div_le_div_of_nonneg_left hlogN_pos.le (by positivity) hden_lt
        _ ≤ (wN - logN) / (ε * logN + 1) :=
            div_le_div_of_nonneg_right hw_sub (by positivity)
    have hQN_le : QN ≤ logN := div_le_self hlogN_pos.le hlogw_ge1
    have hll_le : Real.logb 2 (Real.logb 2 QN) ≤ logN / 8 := by
      have hll8 := logb_logb_le_eight_sqrt hQ
      have hsq_ge : (64 : ℝ) ≤ Real.sqrt QN := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 64)]
        apply Real.sqrt_le_sqrt
        calc (64 : ℝ) ^ 2 = (2 : ℝ) ^ (12 : ℕ) := by norm_num
          _ ≤ (2 : ℝ) ^ (64 : ℕ) := pow_le_pow_right₀ (by norm_num) (by omega)
          _ ≤ QN := hQ
      have hsq := Real.mul_self_sqrt (le_trans (by positivity) hQ)
      have hm := mul_le_mul_of_nonneg_right hsq_ge (Real.sqrt_nonneg QN)
      linarith
    linarith

/-- **Corollary 2(c) (Uniform in `ε = ε(N)` superlinear-space lower bound):**
There exists a single absolute threshold `N₀` (independent of `ε`) such that for all `N ≥ N₀`,
`w = 2 ⌈log₂ N⌉`, ALL `ε ∈ (0, 1/16]`, and ALL `S ≤ N^(1 + ε)`, every deterministic exact
membership structure fails amortized cost
`min((1/2) log₂ log₂(log₂ N / log₂ w) - 5/2, 1 / (8 * ε) - 3/2)` on some delete-free distinct
sequence of length `m ∈ [N, 2N]`. -/
theorem cor2c_superlinear_space_uniform :
    ∃ N₀ : ℕ, 16 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      let w : ℕ := 2 * Nat.ceil (Real.logb 2 (N : ℝ))
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 16 →
        ∀ S : ℕ, (S : ℝ) ≤ (N : ℝ) ^ (1 + ε) →
          ∀ D : MembershipStructure w S,
            ∃ seq : List (Op w),
              IsValidSeq N w seq ∧
              IsDeleteFreeDistinct seq ∧
              N ≤ seq.length ∧ seq.length ≤ 2 * N ∧
              ¬ CorrectlyExecutesWithinAmortized D seq
                (min ((1 / 2 : ℝ) * Real.logb 2 (Real.logb 2
                        (Real.logb 2 (N : ℝ) / Real.logb 2 (w : ℝ))) - 5 / 2)
                     (1 / (8 * ε) - 3 / 2)) := by
  let w : ℕ → ℕ := fun N => 2 * Nat.ceil (Real.logb 2 (N : ℝ))
  obtain ⟨B7, _, hB7⟩ := eventually_mul_logb_pow_seven_le_self 10000000
  have hw_atTop : Filter.Tendsto (fun N : ℕ => (w N : ℝ)) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro B
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (tendsto_logb_atTop_nat.eventually_ge_atTop B)
    refine ⟨N₁, fun N hN => ?_⟩
    have hlog := hN₁ N hN
    have hceil : Real.logb 2 (N : ℝ) ≤ (Nat.ceil (Real.logb 2 (N : ℝ)) : ℝ) := Nat.le_ceil _
    dsimp [w]; push_cast
    have hlog0 : 0 ≤ (Nat.ceil (Real.logb 2 (N : ℝ)) : ℝ) := Nat.cast_nonneg _
    linarith
  have h1 : ∀ᶠ N : ℕ in Filter.atTop,
      Real.logb 2 (w N : ℝ) / Real.logb 2 (N : ℝ) ≤ 1 / ((2 ^ 64 : ℕ) : ℝ) := by
    have hpos : (0 : ℝ) < 1 / ((2 ^ 64 : ℕ) : ℝ) := by norm_num
    exact ((tendsto_order.mp two_ceil_logb_subpoly).2 (1 / ((2 ^ 64 : ℕ) : ℝ)) hpos).mono
      fun _ h => h.le
  have h2 : ∀ᶠ N : ℕ in Filter.atTop, max 1000000 B7 ≤ (w N : ℝ) :=
    hw_atTop.eventually_ge_atTop _
  have h3 : ∀ᶠ N : ℕ in Filter.atTop, (16 : ℝ) ≤ Real.logb 2 (N : ℝ) :=
    tendsto_logb_atTop_nat.eventually_ge_atTop 16
  have hall : ∀ᶠ N : ℕ in Filter.atTop,
      16 ≤ N ∧
      Real.logb 2 (w N : ℝ) / Real.logb 2 (N : ℝ) ≤ 1 / ((2 ^ 64 : ℕ) : ℝ) ∧
      max 1000000 B7 ≤ (w N : ℝ) ∧
      (16 : ℝ) ≤ Real.logb 2 (N : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 16, h1, h2, h3] with N a b c1 d1
    exact ⟨a, b, c1, d1⟩
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp hall
  refine ⟨max 16 N₁, le_max_left _ _, fun N hNge ε hε hε_le S hS D => ?_⟩
  obtain ⟨hN, hsub, hwbig, hlogbig16⟩ := hN₁ N (le_trans (le_max_right _ _) hNge)
  have hw1 : 1000000 ≤ w N := by
    have : (1000000 : ℝ) ≤ (w N : ℝ) := le_trans (le_max_left _ _) hwbig
    exact_mod_cast this
  have hw7 : 10000000 * (Real.logb 2 (w N : ℝ)) ^ 7 ≤ (w N : ℝ) :=
    hB7 (w N : ℝ) (le_trans (le_max_right _ _) hwbig)
  have hlogN_pos : 0 < Real.logb 2 (N : ℝ) := by linarith
  have hw_ceil : Nat.ceil (Real.logb 2 (N : ℝ)) + 2 ≤ w N := by
    have h4 : 4 ≤ Nat.ceil (Real.logb 2 (N : ℝ)) := by
      have : (4 : ℝ) ≤ (Nat.ceil (Real.logb 2 (N : ℝ)) : ℝ) :=
        le_trans (by linarith) (Nat.le_ceil _)
      exact_mod_cast this
    dsimp [w]; omega
  have hw_sub : Real.logb 2 (N : ℝ) ≤ (w N : ℝ) - Real.logb 2 (N : ℝ) := by
    have hceil : Real.logb 2 (N : ℝ) ≤ (Nat.ceil (Real.logb 2 (N : ℝ)) : ℝ) := Nat.le_ceil _
    dsimp [w]; push_cast; linarith
  have hmin_eq : min (Real.logb 2 (N : ℝ)) ((w N : ℝ) - Real.logb 2 (N : ℝ)) =
      Real.logb 2 (N : ℝ) := min_eq_left hw_sub
  have hlogw_ge1 : (1 : ℝ) ≤ Real.logb 2 (w N : ℝ) := by
    have hw2 : (2 : ℝ) ≤ (w N : ℝ) := by exact_mod_cast (show 2 ≤ w N by omega)
    calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)).symm
      _ ≤ Real.logb 2 (w N : ℝ) := Real.logb_le_logb_of_le (by norm_num) (by norm_num) hw2
  have hlogw_pos : 0 < Real.logb 2 (w N : ℝ) := by linarith
  have hQ : (2 : ℝ) ^ (64 : ℕ) ≤
      min (Real.logb 2 (N : ℝ)) ((w N : ℝ) - Real.logb 2 (N : ℝ)) / Real.logb 2 (w N : ℝ) := by
    rw [hmin_eq, le_div_iff₀ hlogw_pos]
    have h264_eq : ((2 ^ 64 : ℕ) : ℝ) = (2 : ℝ) ^ (64 : ℕ) := by norm_num
    have h264_pos : (0 : ℝ) < ((2 ^ 64 : ℕ) : ℝ) := by norm_num
    rw [← h264_eq]
    have h1 := (div_le_iff₀ hlogN_pos).mp hsub
    have h2 := mul_le_mul_of_nonneg_left h1 h264_pos.le
    have hcancel : ((2 ^ 64 : ℕ) : ℝ) * (1 / ((2 ^ 64 : ℕ) : ℝ) * Real.logb 2 (N : ℝ)) =
        Real.logb 2 (N : ℝ) := by
      rw [← mul_assoc, mul_one_div_cancel h264_pos.ne', one_mul]
    rwa [hcancel] at h2
  have hRatio : 8 ≤ ((w N : ℝ) - Real.logb 2 (N : ℝ)) / (((1 + ε) - 1) * Real.logb 2 (N : ℝ) + 1) := by
    have hden_pos : 0 < ε * Real.logb 2 (N : ℝ) + 1 := by positivity
    rw [show (1 + ε) - 1 = ε by ring, le_div_iff₀ hden_pos]
    have h8_le : 8 * (ε * Real.logb 2 (N : ℝ) + 1) ≤ Real.logb 2 (N : ℝ) := by
      have h1 : 8 * ε * Real.logb 2 (N : ℝ) ≤ (1 / 2 : ℝ) * Real.logb 2 (N : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) hlogN_pos.le
      have h2 : (8 : ℝ) ≤ (1 / 2 : ℝ) * Real.logb 2 (N : ℝ) := by linarith
      linarith
    linarith
  obtain ⟨seq, hval, hdf, hlo, hhi, hbad⟩ :=
    thm3a_poly_space_quantitative (1 + ε) (by linarith) N (w N) S hN hw_ceil hw1 hw7 hS hQ hRatio D
  rw [hmin_eq, show (1 + ε) - 1 = ε by ring] at hbad
  refine ⟨seq, hval, hdf, hlo, hhi, fun hc_am => hbad ⟨hc_am.1, le_trans hc_am.2 ?_⟩⟩
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  exact cor2c_min_le hε hlogN_pos hlogw_ge1 hw_sub (by rwa [hmin_eq] at hQ)

/-- **Theorem 4(a) (Quantitative linear-space AMQ rate, arbitrary `S ≤ C * N`):**
Matches `PROOF.md` line 54: for any constant `C ≥ 1`, there exists `N₀(C)` such that for all
`N ≥ N₀`, `w = 2 ⌈log₂ N⌉`, ALL `S ≤ C * N`, and ALL `δ ≥ 0` whose effective AMQ headroom
`Q = min(log₂ N, amqLogM N w δ) / log₂ w` exceeds `max(2^64, (32 log₂ C)^2)`, every
deterministic dynamic `δ`-AMQ structure fails amortized cost `(1/2) log₂(log₂ Q) - 5/2`. -/
theorem thm4a_amq_linear_space_quantitative
    (C : ℕ) (hC : 1 ≤ C) :
    ∃ N₀ : ℕ, 16 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      let w : ℕ := 2 * Nat.ceil (Real.logb 2 (N : ℝ))
      ∀ S : ℕ, S ≤ C * N →
        ∀ δ : ℝ, 0 ≤ δ →
          let Q : ℝ := min (Real.logb 2 (N : ℝ)) (amqLogM N w δ) / Real.logb 2 (w : ℝ)
          max ((2 : ℝ) ^ (64 : ℕ)) ((32 * Real.logb 2 (C : ℝ)) ^ (2 : ℕ)) ≤ Q →
          ∀ D : MembershipStructure w S,
            ∃ seq : List (Op w),
              IsValidSeq N w seq ∧
              IsDeleteFreeDistinct seq ∧
              N ≤ seq.length ∧ seq.length ≤ 2 * N ∧
              ¬ CorrectlyExecutesDeltaAMQWithinAmortized D δ seq
                ((1 / 2 : ℝ) * Real.logb 2 (Real.logb 2 Q) - 5 / 2) := by
  let w : ℕ → ℕ := fun N => 2 * Nat.ceil (Real.logb 2 (N : ℝ))
  obtain ⟨B7, _, hB7⟩ := eventually_mul_logb_pow_seven_le_self 10000000
  have hw_atTop : Filter.Tendsto (fun N : ℕ => (w N : ℝ)) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro B
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (tendsto_logb_atTop_nat.eventually_ge_atTop B)
    refine ⟨N₁, fun N hN => ?_⟩
    have hlog := hN₁ N hN
    have hceil : Real.logb 2 (N : ℝ) ≤ (Nat.ceil (Real.logb 2 (N : ℝ)) : ℝ) := Nat.le_ceil _
    dsimp [w]; push_cast
    have h0 : 0 ≤ (Nat.ceil (Real.logb 2 (N : ℝ)) : ℝ) := Nat.cast_nonneg _
    linarith
  have hall : ∀ᶠ N : ℕ in Filter.atTop,
      16 ≤ N ∧ max 1000000 B7 ≤ (w N : ℝ) ∧ (4 : ℝ) ≤ Real.logb 2 (N : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 16,
      hw_atTop.eventually_ge_atTop (max 1000000 B7),
      tendsto_logb_atTop_nat.eventually_ge_atTop 4] with N a b c1
    exact ⟨a, b, c1⟩
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp hall
  refine ⟨max 16 N₁, le_max_left _ _, fun N hNge S hS δ hδ hQbig D => ?_⟩
  obtain ⟨hN, hwbig, hlog4⟩ := hN₁ N (le_trans (le_max_right _ _) hNge)
  have hw1 : 1000000 ≤ w N := by
    have : (1000000 : ℝ) ≤ (w N : ℝ) := le_trans (le_max_left _ _) hwbig
    exact_mod_cast this
  have hw7 : 10000000 * (Real.logb 2 (w N : ℝ)) ^ 7 ≤ (w N : ℝ) :=
    hB7 (w N : ℝ) (le_trans (le_max_right _ _) hwbig)
  have hw_ceil : Nat.ceil (Real.logb 2 (N : ℝ)) + 2 ≤ w N := by
    have h4 : 4 ≤ Nat.ceil (Real.logb 2 (N : ℝ)) := by
      have : (4 : ℝ) ≤ (Nat.ceil (Real.logb 2 (N : ℝ)) : ℝ) := le_trans hlog4 (Nat.le_ceil _)
      exact_mod_cast this
    dsimp [w]; omega
  set Q : ℝ := min (Real.logb 2 (N : ℝ)) (amqLogM N (w N) δ) / Real.logb 2 (w N : ℝ)
  have hQ64 : (2 : ℝ) ^ (64 : ℕ) ≤ Q := le_trans (le_max_left _ _) hQbig
  have hQC : (32 * Real.logb 2 (C : ℝ)) ^ (2 : ℕ) ≤ Q := le_trans (le_max_right _ _) hQbig
  have hlogw_ge1 : (1 : ℝ) ≤ Real.logb 2 (w N : ℝ) := by
    have hw2 : (2 : ℝ) ≤ (w N : ℝ) := by exact_mod_cast (show 2 ≤ w N by omega)
    calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)).symm
      _ ≤ Real.logb 2 (w N : ℝ) := Real.logb_le_logb_of_le (by norm_num) (by norm_num) hw2
  have hM_ge_Q : Q ≤ amqLogM N (w N) δ := by
    have h1 : Q * Real.logb 2 (w N : ℝ) ≤ amqLogM N (w N) δ :=
      le_trans (le_of_eq (div_mul_cancel₀ _ (by linarith))) (min_le_right _ _)
    have h2 : Q * 1 ≤ Q * Real.logb 2 (w N : ℝ) :=
      mul_le_mul_of_nonneg_left hlogw_ge1 (le_trans (by positivity) hQ64)
    linarith
  have hC_head : C = 1 ∨ 8 ≤ amqLogM N (w N) δ / Real.logb 2 (C : ℝ) := by
    by_cases hC1 : C = 1
    · exact Or.inl hC1
    · right
      have hC2 : 2 ≤ C := by omega
      have hlogC_ge1 : (1 : ℝ) ≤ Real.logb 2 (C : ℝ) := by
        calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)).symm
          _ ≤ Real.logb 2 (C : ℝ) :=
              Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hC2)
      rw [le_div_iff₀ (by linarith)]
      have h1024 : 1024 * Real.logb 2 (C : ℝ) ^ 2 ≤ Q := by
        have hsq : (32 * Real.logb 2 (C : ℝ)) ^ (2 : ℕ) = 1024 * Real.logb 2 (C : ℝ) ^ 2 := by ring
        linarith
      have h8 : 8 * Real.logb 2 (C : ℝ) ≤ 1024 * Real.logb 2 (C : ℝ) ^ 2 := by
        have hsq_ge : Real.logb 2 (C : ℝ) ≤ Real.logb 2 (C : ℝ) ^ 2 := by
          have hm := mul_le_mul_of_nonneg_right hlogC_ge1 (by linarith : 0 ≤ Real.logb 2 (C : ℝ))
          have hsq : Real.logb 2 (C : ℝ) * Real.logb 2 (C : ℝ) = Real.logb 2 (C : ℝ) ^ 2 := by ring
          linarith
        linarith
      linarith
  obtain ⟨seq, hval, hdf, hlo, hhi, hbad⟩ :=
    thm4a_amq_quantitative N (w N) C δ hN hw_ceil hC hδ hw1 hw7 hQ64 hC_head (embedStructure hS D)
  rw [correctlyExecutesDeltaAMQWithinAmortized_embedStructure] at hbad
  refine ⟨seq, hval, hdf, hlo, hhi, fun hc_am => hbad ⟨hc_am.1, le_trans hc_am.2 ?_⟩⟩
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  let M_log : ℝ := amqLogM N (w N) δ
  let d₁ : ℕ := Nat.floor (Real.logb 2 (Real.logb 2 Q) - 3)
  let d₂ : ℕ := Nat.floor ((M_log / 2 - 1) / Real.logb 2 (C : ℝ))
  let d : ℕ := if C = 1 then d₁ else min d₁ d₂
  have hlogQ_ge64 : (64 : ℝ) ≤ Real.logb 2 Q := by
    calc (64 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (64 : ℕ)) := (logb_two_pow_nat 64).symm
      _ ≤ Real.logb 2 Q := Real.logb_le_logb_of_le (by norm_num) (by positivity) hQ64
  have hllQ_ge6 : (6 : ℝ) ≤ Real.logb 2 (Real.logb 2 Q) := by
    calc (6 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (6 : ℕ)) := (logb_two_pow_nat 6).symm
      _ ≤ Real.logb 2 (Real.logb 2 Q) :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity) (by norm_num; exact hlogQ_ge64)
  have hd₁_ge3 : 3 ≤ d₁ := Nat.le_floor (by push_cast; linarith)
  have hd₁_lb : (1 / 2 : ℝ) * Real.logb 2 (Real.logb 2 Q) - 5 / 2 ≤ ((d₁ - 1 : ℕ) : ℝ) / 2 := by
    have hlt := Nat.lt_floor_add_one (Real.logb 2 (Real.logb 2 Q) - 3)
    have hsub : ((d₁ - 1 : ℕ) : ℝ) = (d₁ : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ d₁), Nat.cast_one]
    rw [hsub]
    dsimp [d₁] at hlt ⊢
    linarith
  have hd_eq : d = d₁ := by
    dsimp [d]
    split_ifs with hC1
    · rfl
    · apply min_eq_left
      have hC2 : 2 ≤ C := by omega
      have hlogC_ge1 : (1 : ℝ) ≤ Real.logb 2 (C : ℝ) := by
        calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)).symm
          _ ≤ Real.logb 2 (C : ℝ) :=
              Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hC2)
      apply Nat.floor_mono
      rw [le_div_iff₀ (by linarith)]
      have hll_le : Real.logb 2 (Real.logb 2 Q) ≤ 8 * Real.sqrt Q := logb_logb_le_eight_sqrt hQ64
      have hC_sqrt : 32 * Real.logb 2 (C : ℝ) ≤ Real.sqrt Q := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ 32 * Real.logb 2 (C : ℝ))]
        exact Real.sqrt_le_sqrt hQC
      have hQ_sq : Real.sqrt Q * Real.sqrt Q = Q := Real.mul_self_sqrt (le_trans (by positivity) hQ64)
      have h8Q : 8 * Real.sqrt Q * Real.logb 2 (C : ℝ) ≤ Q / 4 := by
        have hm := mul_le_mul_of_nonneg_left hC_sqrt (Real.sqrt_nonneg Q)
        linarith
      have hQ4 : (4 : ℝ) ≤ Q :=
        le_trans (calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
          _ ≤ (2 : ℝ) ^ (64 : ℕ) := pow_le_pow_right₀ (by norm_num) (by omega)) hQ64
      have hmul_le : (Real.logb 2 (Real.logb 2 Q) - 3) * Real.logb 2 (C : ℝ) ≤
          8 * Real.sqrt Q * Real.logb 2 (C : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      linarith
  change (1 / 2 : ℝ) * Real.logb 2 (Real.logb 2 Q) - 5 / 2 ≤ ((d - 1 : ℕ) : ℝ) / 2
  rw [hd_eq]
  exact hd₁_lb

end CellProbeMembership.Internal
