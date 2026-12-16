import Solution.Decoupled.InductiveBound
import Solution.RealisticRandomness

/-!
# Decoupled Cell-Probe, Sub-Exponential Space, Unbounded Keys, and External-Memory (I/O) Lower Bounds (Theorem 7)

Formalizes Section 8 (Proposition 8.1(2)–(3) and Theorem 7(a)–(d)) of `PROOF.md` on top of the
decoupled Delta-Replay engine (`Solution.Decoupled.Defs`, `Solution.Decoupled.FirstProbe`,
`Solution.Decoupled.DepthCollapse`, `Solution.Decoupled.Params`, `Solution.Decoupled.InductiveBound`)
and Lemma 7.1 (`exists_heavy_subset_of_entropy` in `Solution.RealisticRandomness`):

1. **Multi-bank ensemble concatenation with internal RAM (`mkDecEnsembleCacheStruct`,
   `dec_ensemble_io_cell_changes`):** combines `K` deterministic `(u, bCell, C * N, M_ram)`
   structures into a single decoupled `(d, ⌈log₂ K⌉ + M_ram, 1)`-structure over `(K * C) * N`
   cells via cap-and-freeze simulation.
2. **Proposition 8.1(2)–(3) (`dec_worst_case_io_lower_bound`, `dec_amortized_io_lower_bound`,
   `dec_symmetric_amortized_io_lower_bound`):** worst-case and amortized external-memory I/O
   drivers with free mutable internal RAM `M_ram ≤ N / β^{d(L,0,1)}`.
3. **Theorem 7(a) (`thm7a_decoupled_amortized_lower_bound`):** unified decoupled amortized I/O
   lower bound covering sub-exponential space `S ≤ 2^{N^{o(1)}}`, unbounded keys `u` (zero upper
   cutoff on `u`), free mutable internal RAM `M_ram ≤ √N`, and exact or `δ`-AMQ membership.
4. **Theorem 7(b) (`thm7b_external_memory_io_linear_blocks`,
   `thm7b_external_memory_io_poly_blocks`):** Aggarwal–Vitter `(N, B_blk, M_ram)` external-memory
   I/O lower bounds (`bCell = B_blk * u`).
5. **Theorem 7(c) (`thm7c_subexponential_space_impossibility`,
   `thm7c_unbounded_keys_impossibility`):** asymptotic impossibility of `O(1)` amortized probes in
   sub-exponential space `S(N) ≤ 2^{f(N)}` (`f(N) = N^{o(1)}`) and for arbitrary unbounded key
   bit-lengths `u(N)`.
6. **Theorem 7(d) (`thm7d_decoupled_io_shannon_entropy`, `thm7d_decoupled_io_uniform_bits`,
   `thm7d_decoupled_io_deterministic_sharp`):** sharp decoupled / external-memory `d`-I/O
   deterministic threshold and `Ω(log N)` random-bit / Shannon-entropy lower bound with threshold
   `N₀(c, η, d)` independent of `u, bCell, M_ram, Ω, μ` and zero upper cutoff on `u`.
-/

namespace CellProbeMembership.Decoupled

open CellProbeMembership.Internal
open scoped Classical

/-! ## 1. Decoupled Headroom & Helper Inequalities -/

/-- Decoupled effective universe headroom `H_dec(N, u, δ)` from Section 8.3 of `PROOF.md`. -/
noncomputable def decHeadroom (N u : ℕ) (δ : ℝ) : ℝ :=
  if δ ≤ 0 then (u : ℝ) - Real.logb 2 (N : ℝ) - 1
  else min ((u : ℝ) - Real.logb 2 (N : ℝ)) (Real.logb 2 (1 / δ)) - 1

private lemma decHeadroom_mul_le {N u : ℕ} {δ : ℝ} (hN : 1 ≤ N) (hδ : 0 ≤ δ) :
    (N : ℝ) * (1 + δ * (2 : ℝ) ^ u / (N : ℝ)) ≤
      (2 : ℝ) ^ ((u : ℝ) - decHeadroom N u δ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have h2u_pos : (0 : ℝ) < (2 : ℝ) ^ u := by positivity
  have heq : (N : ℝ) * (1 + δ * (2 : ℝ) ^ u / (N : ℝ)) = (N : ℝ) + δ * (2 : ℝ) ^ u := by
    field_simp [hNpos.ne']
  rw [heq]
  have hN_rpow : (N : ℝ) = (2 : ℝ) ^ (Real.logb 2 (N : ℝ)) :=
    (Real.rpow_logb (by norm_num) (by norm_num) hNpos).symm
  by_cases hδ0 : δ ≤ 0
  · have hδeq : δ = 0 := le_antisymm hδ0 hδ
    rw [hδeq, zero_mul, add_zero]
    simp only [decHeadroom, le_refl, ↓reduceIte]
    have hexp : (u : ℝ) - ((u : ℝ) - Real.logb 2 (N : ℝ) - 1) = Real.logb 2 (N : ℝ) + 1 := by ring
    rw [hexp, Real.rpow_add (by norm_num), Real.rpow_one, ← hN_rpow]
    linarith
  · push Not at hδ0
    simp only [decHeadroom, not_le.mpr hδ0, ↓reduceIte]
    have h1 : (N : ℝ) ≤ (2 : ℝ) ^ ((u : ℝ) - (min ((u : ℝ) - Real.logb 2 (N : ℝ))
        (Real.logb 2 (1 / δ)) - 1)) / 2 := by
      rw [le_div_iff₀ (by norm_num)]
      have h2N : (N : ℝ) * 2 = (2 : ℝ) ^ (Real.logb 2 (N : ℝ) + 1) := by
        rw [Real.rpow_add (by norm_num), Real.rpow_one, ← hN_rpow]
      rw [h2N]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have hm := min_le_left ((u : ℝ) - Real.logb 2 (N : ℝ)) (Real.logb 2 (1 / δ))
      linarith
    have h2 : δ * (2 : ℝ) ^ u ≤ (2 : ℝ) ^ ((u : ℝ) - (min ((u : ℝ) - Real.logb 2 (N : ℝ))
        (Real.logb 2 (1 / δ)) - 1)) / 2 := by
      rw [le_div_iff₀ (by norm_num)]
      have hδ_inv : δ = (2 : ℝ) ^ (-Real.logb 2 (1 / δ)) := by
        rw [Real.rpow_neg (by norm_num),
          Real.rpow_logb (by norm_num) (by norm_num) (by positivity : (0 : ℝ) < 1 / δ),
          one_div, inv_inv]
      have h2δ : δ * (2 : ℝ) ^ u * 2 = (2 : ℝ) ^ ((u : ℝ) - Real.logb 2 (1 / δ) + 1) := by
        calc δ * (2 : ℝ) ^ u * 2
            = (2 : ℝ) ^ (-Real.logb 2 (1 / δ)) * (2 : ℝ) ^ (u : ℝ) * (2 : ℝ) ^ (1 : ℝ) := by
                rw [← hδ_inv, Real.rpow_natCast, Real.rpow_one]
          _ = (2 : ℝ) ^ ((u : ℝ) - Real.logb 2 (1 / δ) + 1) := by
                rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
                congr 1; ring
      rw [h2δ]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have hm := min_le_right ((u : ℝ) - Real.logb 2 (N : ℝ)) (Real.logb 2 (1 / δ))
      linarith
    linarith

private lemma ceil_div_le_mul {S N : ℕ} (hN : 1 ≤ N) :
    S ≤ max 1 (Nat.ceil ((S : ℝ) / (N : ℝ))) * N := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have h1 : (S : ℝ) / (N : ℝ) ≤ (Nat.ceil ((S : ℝ) / (N : ℝ)) : ℝ) := Nat.le_ceil _
  have h2 : (S : ℝ) ≤ (Nat.ceil ((S : ℝ) / (N : ℝ)) : ℝ) * (N : ℝ) := (div_le_iff₀ hNpos).mp h1
  have h3 : (Nat.ceil ((S : ℝ) / (N : ℝ)) : ℝ) ≤ ((max 1 (Nat.ceil ((S : ℝ) / (N : ℝ))) : ℕ) : ℝ) := by
    exact_mod_cast le_max_right 1 _
  have h4 : (S : ℝ) ≤ ((max 1 (Nat.ceil ((S : ℝ) / (N : ℝ))) : ℕ) : ℝ) * (N : ℝ) := by nlinarith
  have h5 : (S : ℝ) ≤ ((max 1 (Nat.ceil ((S : ℝ) / (N : ℝ))) * N : ℕ) : ℝ) := by
    rw [Nat.cast_mul]; exact h4
  exact_mod_cast h5

private lemma ceil_div_eq_one_of_le {S N : ℕ} (hN : 1 ≤ N) (hSN : S ≤ N) :
    max 1 (Nat.ceil ((S : ℝ) / (N : ℝ))) = 1 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hle1 : (S : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hNpos).mpr (by exact_mod_cast hSN)
  have hcl : Nat.ceil ((S : ℝ) / (N : ℝ)) ≤ 1 := Nat.ceil_le.mpr (by norm_num; exact hle1)
  omega

private lemma ceil_div_le_two_rpow {S N : ℕ} {c : ℝ} (hN : 1 ≤ N) (hc : 1 ≤ c)
    (hS : (S : ℝ) ≤ (N : ℝ) ^ c) :
    ((max 1 (Nat.ceil ((S : ℝ) / (N : ℝ))) : ℕ) : ℝ) ≤ 2 * (N : ℝ) ^ (c - 1) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hrpow1 : (1 : ℝ) ≤ (N : ℝ) ^ (c - 1) := Real.one_le_rpow hN1 (by linarith)
  have hdiv : (S : ℝ) / (N : ℝ) ≤ (N : ℝ) ^ (c - 1) := by
    rw [div_le_iff₀ hNpos, ← Real.rpow_add_one hNpos.ne']
    simpa [sub_add_cancel] using hS
  have hcl : (Nat.ceil ((S : ℝ) / (N : ℝ)) : ℝ) ≤ (N : ℝ) ^ (c - 1) + 1 := by
    have hlt := Nat.ceil_lt_add_one (by positivity : 0 ≤ (S : ℝ) / (N : ℝ))
    linarith
  rcases le_total 1 (Nat.ceil ((S : ℝ) / (N : ℝ))) with h | h
  · rw [max_eq_right h]; linarith
  · rw [max_eq_left h]; push_cast; linarith

private lemma two_mul_le_two_pow (T : ℕ) (hT : 1 ≤ T) : 2 * T ≤ 2 ^ T := by
  induction T, hT using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
      have h2m : 2 ≤ 2 ^ m := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hm)
      rw [Nat.pow_succ]; omega

private lemma d_le_depthExp_dec (d : ℕ) : d ≤ depthExp d := by
  induction d with
  | zero => exact Nat.zero_le _
  | succ L _ =>
      have h := eStep_le_eMax L 0 1 0 0
      unfold eStep at h
      have hbase : L + 1 ≤ dParam (L + 1) 0 1 + 20 := by
        have hstep : ∀ k a b, k ≤ dParam k a b := by
          intro k
          induction k with
          | zero => intro a b; rw [dParam_zero]; omega
          | succ m ihm =>
              intro a b
              rw [dParam_succ]
              have h1 := ihm (a + 1) (b + 1)
              have h2 : dOut m a b + rExp m a b + 2 ≤
                  max (dOut m a b + rExp m a b + 2) (dIn m a b + 3 * rExp m a b + a + 5) :=
                le_max_left _ _
              unfold dOut rExp at h2 ⊢
              omega
        have := hstep (L + 1) 0 1
        omega
      change L + 1 ≤ eMax (L + 1) 0 1 0 0
      omega

private lemma four_thirds_lt_two_log_two_dec : (1 / 2 : ℝ) < Real.log 2 := by
  linarith [four_thirds_lt_two_mul_log_two]

private lemma rpow_two_ge_four_mul {t : ℝ} (ht : 16 ≤ t) : 4 * t ≤ (2 : ℝ) ^ t := by
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := four_thirds_lt_two_log_two_dec
  have hu : 0 ≤ t / 2 := by linarith
  have hexp1 : Real.exp (t / 2) ≤ (2 : ℝ) ^ t := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    apply Real.exp_le_exp.mpr
    nlinarith
  have hsum := Real.sum_le_exp_of_nonneg hu 4
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.factorial, pow_zero, pow_one] at hsum
  have hcube : 4 * t ≤ (t / 2) ^ 3 / ((3 * (2 * (1 * 1)) : ℕ) : ℝ) := by
    push_cast
    nlinarith [sq_nonneg t]
  have hnn1 : 0 ≤ (t / 2) ^ 2 / ((2 * (1 * 1) : ℕ) : ℝ) := by positivity
  linarith

private lemma logb_two_le_self_of_ge64 {x : ℝ} (hx : 64 ≤ x) : Real.logb 2 x ≤ x := by
  have h1 : x ≤ (2 : ℝ) ^ (x / 4) := by
    have := rpow_two_ge_four_mul (t := x / 4) (by linarith)
    linarith
  have h2 : (2 : ℝ) ^ (x / 4) ≤ (2 : ℝ) ^ x :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have h3 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by linarith) (le_trans h1 h2)
  rwa [Real.logb_rpow (by norm_num) (by norm_num)] at h3

private lemma logb_two_pow_nat_dec (n : ℕ) : Real.logb 2 ((2 : ℝ) ^ n) = (n : ℝ) := by
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]

/-! ## 2. Multi-Bank Ensemble Concatenation with Internal RAM (`dec_ensemble_io_cell_changes`) -/

/-- Decoupled depth-`d` ensemble cache structure combining `K` structures `(u, bCell, C * N, M_ram)`
into `(K * C) * N` external cells with `numCache = K * 2 ^ M_ram ≤ 2 ^ (⌈log₂ K⌉ + M_ram)`. -/
noncomputable def mkDecEnsembleCacheStruct {u bCell K C N M_ram : ℕ} (hK : 1 ≤ K) (d : ℕ)
    (D : Fin K → IOMembershipStructure u bCell (C * N) M_ram) :
    DecCacheStruct u bCell ((K * C) * N) d (Nat.clog 2 K + M_ram) 1 Finset.univ where
  numCache := K * 2 ^ M_ram
  hNumPos := Nat.mul_pos (by omega) (Nat.pos_of_ne_zero (by positivity))
  hNumLe := by
    rw [pow_add]
    exact Nat.mul_le_mul_right _ (Nat.le_pow_clog (by norm_num) K)
  active _ := Finset.univ
  hActiveSub _ := Finset.Subset.refl _
  hActiveCard _ := by simp
  rtree v x :=
    let p := (finProdFinEquiv (m := K) (n := 2 ^ M_ram)).symm v
    shiftROTree p.1 (extractIOROTree d ((D p.1).tree p.2 (.lookup x)))
  hDepth v x _ := by
    dsimp only
    rw [shiftROTree_depth]
    exact extractIOROTree_depth_le d _

/-- Cap-and-freeze per-bank state along pure distinct insertions. -/
private structure IOFrzState (u bCell S M_ram : ℕ) where
  mem : Mem bCell S
  cache : Fin (2 ^ M_ram)
  setState : Finset (Fin (2 ^ u))
  cost : ℕ
  alive : Bool

private noncomputable def ioFrzInit {u bCell S M_ram : ℕ}
    (D : IOMembershipStructure u bCell S M_ram) (M_init : Mem bCell S) (c_init : Fin (2 ^ M_ram))
    (d : ℕ) (δ : ℝ) : IOFrzState u bCell S M_ram :=
  let ok : Bool :=
    decide (IsIODeltaValid D δ M_init c_init ∅ ∧
      ∀ x : Fin (2 ^ u), (execIOTree M_init (D.tree c_init (.lookup x))).2.2.2 ≤ d)
  ⟨M_init, c_init, ∅, 0, ok⟩

private noncomputable def ioFrzStepOne {u bCell S M_ram : ℕ}
    (D : IOMembershipStructure u bCell S M_ram) (d : ℕ) (δ : ℝ) (B_cc : ℕ)
    (st : IOFrzState u bCell S M_ram) (k : Fin (2 ^ u)) : IOFrzState u bCell S M_ram :=
  let X' := insert k st.setState
  if st.alive then
    let res := execIOTree st.mem (D.tree st.cache (.insert k))
    let M' := res.1
    let c' := res.2.1
    let dc := Internal.hammingDist st.mem M'
    if st.cost + dc ≤ B_cc ∧ IsIODeltaValid D δ M' c' X' ∧
        ∀ x : Fin (2 ^ u), (execIOTree M' (D.tree c' (.lookup x))).2.2.2 ≤ d then
      ⟨M', c', X', st.cost + dc, true⟩
    else
      ⟨st.mem, st.cache, X', st.cost, false⟩
  else
    ⟨st.mem, st.cache, X', st.cost, false⟩

private noncomputable def ioFrzRun {u bCell S M_ram : ℕ}
    (D : IOMembershipStructure u bCell S M_ram) (d : ℕ) (δ : ℝ) (B_cc : ℕ)
    (st : IOFrzState u bCell S M_ram) : List (Fin (2 ^ u)) → IOFrzState u bCell S M_ram
  | [] => st
  | k :: rest => ioFrzRun D d δ B_cc (ioFrzStepOne D d δ B_cc st k) rest

private lemma ioFrzRun_append {u bCell S M_ram : ℕ}
    (D : IOMembershipStructure u bCell S M_ram) (d : ℕ) (δ : ℝ) (B_cc : ℕ)
    (st : IOFrzState u bCell S M_ram) (ks₁ ks₂ : List (Fin (2 ^ u))) :
    ioFrzRun D d δ B_cc st (ks₁ ++ ks₂) =
      ioFrzRun D d δ B_cc (ioFrzRun D d δ B_cc st ks₁) ks₂ := by
  induction ks₁ generalizing st with
  | nil => rfl
  | cons k rest ih => exact ih _

private lemma ioFrzStepOne_props {u bCell S M_ram : ℕ}
    (D : IOMembershipStructure u bCell S M_ram) (d : ℕ) (δ : ℝ) (B_cc : ℕ)
    (st : IOFrzState u bCell S M_ram) (k : Fin (2 ^ u)) (hc : st.cost ≤ B_cc) :
    let st' := ioFrzStepOne D d δ B_cc st k
    st'.cost ≤ B_cc ∧ st.cost ≤ st'.cost ∧
      Internal.hammingDist st.mem st'.mem ≤ st'.cost - st.cost ∧
      st'.setState = insert k st.setState := by
  dsimp only [ioFrzStepOne]
  split_ifs with h1 h2
  · refine ⟨h2.1, Nat.le_add_right _ _, by rw [Nat.add_sub_cancel_left], rfl⟩
  · refine ⟨hc, le_rfl, by simp [Internal.hammingDist_self], rfl⟩
  · refine ⟨hc, le_rfl, by simp [Internal.hammingDist_self], rfl⟩

private lemma ioFrzRun_props {u bCell S M_ram : ℕ}
    (D : IOMembershipStructure u bCell S M_ram) (d : ℕ) (δ : ℝ) (B_cc : ℕ)
    (st : IOFrzState u bCell S M_ram) (ks : List (Fin (2 ^ u))) (hc : st.cost ≤ B_cc) :
    let st' := ioFrzRun D d δ B_cc st ks
    st'.cost ≤ B_cc ∧ st.cost ≤ st'.cost ∧
      Internal.hammingDist st.mem st'.mem ≤ st'.cost - st.cost ∧
      st'.setState = st.setState ∪ ks.toFinset := by
  induction ks generalizing st with
  | nil =>
      refine ⟨hc, le_rfl, by simp [ioFrzRun, Internal.hammingDist_self], by simp [ioFrzRun]⟩
  | cons k rest ih =>
      obtain ⟨hc1, hle1, hd1, hX1⟩ := ioFrzStepOne_props D d δ B_cc st k hc
      obtain ⟨hc2, hle2, hd2, hX2⟩ := ih (ioFrzStepOne D d δ B_cc st k) hc1
      refine ⟨hc2, le_trans hle1 hle2, ?_, ?_⟩
      · have htri := Internal.hammingDist_triangle st.mem (ioFrzStepOne D d δ B_cc st k).mem
          (ioFrzRun D d δ B_cc (ioFrzStepOne D d δ B_cc st k) rest).mem
        change Internal.hammingDist st.mem
            (ioFrzRun D d δ B_cc (ioFrzStepOne D d δ B_cc st k) rest).mem ≤
          (ioFrzRun D d δ B_cc (ioFrzStepOne D d δ B_cc st k) rest).cost - st.cost
        omega
      · simp only [ioFrzRun, hX2, hX1, List.toFinset_cons]
        ext x; simp

private lemma ioFrzRun_eq_of_good {u bCell S M_ram : ℕ}
    (D : IOMembershipStructure u bCell S M_ram) (M_init : Mem bCell S) (c_init : Fin (2 ^ M_ram))
    (d : ℕ) (δ : ℝ) (B_cc : ℕ) (ks : List (Fin (2 ^ u)))
    (hgood : IsIOGoodOnInserts D M_init c_init d δ B_cc ks) :
    let st := ioFrzRun D d δ B_cc (ioFrzInit D M_init c_init d δ) ks
    st.alive = true ∧
      st.mem = (execIOSeqFrom D M_init c_init ∅ (ks.map Op.insert)).1 ∧
      st.cache = (execIOSeqFrom D M_init c_init ∅ (ks.map Op.insert)).2.1 ∧
      st.cost = ioCellChangesFrom D M_init c_init (ks.map Op.insert) ∧
      st.setState = ks.toFinset := by
  suffices h : ∀ t : ℕ, t ≤ ks.length →
      let st := ioFrzRun D d δ B_cc (ioFrzInit D M_init c_init d δ) (ks.take t)
      st.alive = true ∧
        st.mem = (execIOSeqFrom D M_init c_init ∅ ((ks.take t).map Op.insert)).1 ∧
        st.cache = (execIOSeqFrom D M_init c_init ∅ ((ks.take t).map Op.insert)).2.1 ∧
        st.cost = ioCellChangesFrom D M_init c_init ((ks.take t).map Op.insert) ∧
        st.setState = (ks.take t).toFinset by
    simpa [List.take_length] using h ks.length le_rfl
  intro t ht
  induction t with
  | zero =>
      have h0 := hgood.1 0 (Nat.zero_le _)
      simp only [List.take_zero, List.map_nil, execIOSeqFrom, List.toFinset_nil] at h0
      refine ⟨?_, rfl, rfl, rfl, rfl⟩
      simp only [List.take_zero, ioFrzRun, ioFrzInit]
      exact decide_eq_true h0
  | succ t ih =>
      obtain ⟨ha, hm, hca, hc, hX⟩ := ih (by omega)
      have htake : ks.take (t + 1) = ks.take t ++ [ks[t]'(by omega)] :=
        List.take_succ_eq_append_getElem (by omega)
      rw [htake, ioFrzRun_append]
      dsimp only [ioFrzRun, ioFrzStepOne]
      rw [ha, hm, hca, hc, hX]
      have hmap_snoc : ((ks.take t ++ [ks[t]'(by omega)]).map Op.insert) =
          (ks.take t).map Op.insert ++ [Op.insert (ks[t]'(by omega))] := List.map_append
      set prev := execIOSeqFrom D M_init c_init ∅ ((ks.take t).map Op.insert)
      set step := execIOTree prev.1 (D.tree prev.2.1 (.insert (ks[t]'(by omega))))
      have hmem_snoc :
          (execIOSeqFrom D M_init c_init ∅ ((ks.take t ++ [ks[t]'(by omega)]).map Op.insert)).1 =
            step.1 := by
        rw [hmap_snoc, execIOSeqFrom_append]
        simp [execIOSeqFrom, prev, step]
      have hcache_snoc :
          (execIOSeqFrom D M_init c_init ∅ ((ks.take t ++ [ks[t]'(by omega)]).map Op.insert)).2.1 =
            step.2.1 := by
        rw [hmap_snoc, execIOSeqFrom_append]
        simp [execIOSeqFrom, prev, step]
      have hcc_snoc :
          ioCellChangesFrom D M_init c_init ((ks.take t ++ [ks[t]'(by omega)]).map Op.insert) =
            ioCellChangesFrom D M_init c_init ((ks.take t).map Op.insert) +
              Internal.hammingDist prev.1 step.1 := by
        rw [hmap_snoc, ioCellChangesFrom_append]
        simp [ioCellChangesFrom, prev, step]
      have hX_snoc : (ks.take t ++ [ks[t]'(by omega)]).toFinset =
          insert (ks[t]'(by omega)) (ks.take t).toFinset := by
        rw [List.toFinset_append, List.toFinset_cons, List.toFinset_nil, Finset.union_comm]
        simp
      have hcc_le : ioCellChangesFrom D M_init c_init
          ((ks.take t ++ [ks[t]'(by omega)]).map Op.insert) ≤ B_cc := by
        have hsplit : ks = ks.take (t + 1) ++ ks.drop (t + 1) := (List.take_append_drop _ _).symm
        have htot := hgood.2
        rw [hsplit, List.map_append, ioCellChangesFrom_append, htake] at htot
        omega
      have hgood_t1 := hgood.1 (t + 1) ht
      rw [htake] at hgood_t1
      have hcond :
          ioCellChangesFrom D M_init c_init ((ks.take t).map Op.insert) +
              Internal.hammingDist prev.1 step.1 ≤ B_cc ∧
            IsIODeltaValid D δ step.1 step.2.1
              (insert (ks[t]'(by omega)) (ks.take t).toFinset) ∧
            ∀ x : Fin (2 ^ u), (execIOTree step.1 (D.tree step.2.1 (.lookup x))).2.2.2 ≤ d := by
        refine ⟨by omega, ?_, ?_⟩
        · rw [← hmem_snoc, ← hcache_snoc, ← hX_snoc]; exact hgood_t1.1
        · intro x; rw [← hmem_snoc, ← hcache_snoc]; exact hgood_t1.2 x
      change (if true = true then
          if ioCellChangesFrom D M_init c_init ((ks.take t).map Op.insert) +
              Internal.hammingDist prev.1 step.1 ≤ B_cc ∧
            IsIODeltaValid D δ step.1 step.2.1
              (insert (ks[t]'(by omega)) (ks.take t).toFinset) ∧
            ∀ x : Fin (2 ^ u), (execIOTree step.1 (D.tree step.2.1 (.lookup x))).2.2.2 ≤ d then
            IOFrzState.mk step.1 step.2.1 (insert (ks[t]'(by omega)) (ks.take t).toFinset)
              (ioCellChangesFrom D M_init c_init ((ks.take t).map Op.insert) +
                Internal.hammingDist prev.1 step.1) true
          else IOFrzState.mk prev.1 prev.2.1 (insert (ks[t]'(by omega)) (ks.take t).toFinset)
              (ioCellChangesFrom D M_init c_init ((ks.take t).map Op.insert)) false
        else _).alive = true ∧ _
      rw [ite_eq_left rfl, ite_eq_left hcond]
      exact ⟨rfl, hmem_snoc.symm, hcache_snoc.symm, hcc_snoc.symm, hX_snoc.symm⟩

private lemma dec_flatten_valid_batch_seq {u : ℕ}
    (U X : Finset (Fin (2 ^ u))) (H : List (Batch u))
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

private lemma dec_flatten_len_eq_totalOps {u : ℕ} (H : List (Batch u)) :
    H.flatten.length = totalOps H := by
  induction H with
  | nil => rfl
  | cons b rest ih => simp [totalOps, ih]

private lemma dec_isValidBatchSeqFrom_take {u : ℕ} (U X : Finset (Fin (2 ^ u)))
    (H : List (Batch u)) (hH : IsValidBatchSeqFrom U X H) (j : ℕ) :
    IsValidBatchSeqFrom U X (H.take j) := by
  induction j generalizing X H with
  | zero => simp [IsValidBatchSeqFrom]
  | succ j ih =>
      cases H with
      | nil => simp [IsValidBatchSeqFrom]
      | cons b rest => exact ⟨hH.1, ih (applyBatch X b) rest hH.2⟩

/-- **Decoupled `K`-Ensemble Cell-Change Lower Bound with Mutable Internal RAM:**
Combines `K` structures `(u, bCell, C * N, M_ram)` into `(K * C) * N` cells with cache budget
`⌈log₂ K⌉ + M_ram`. Under `(H2)/(H3)` with `wEff ≥ effWidth bCell ((K * C) * N)` and
`K * B_cc ≤ T' * N`, there exists a single pairwise-distinct insertion sequence `ks` (`|ks| ≤ N`)
on which no member `i : Fin K` is `(d, δ, B_cc)`-good. -/
theorem dec_ensemble_io_cell_changes
    (N u bCell wEff K C d T' B_cc β M_ram : ℕ) (δ : ℝ)
    (hN : 16 ≤ N)
    (hK : 1 ≤ K)
    (hC : 1 ≤ C)
    (hT' : 1 ≤ T')
    (hδ : 0 ≤ δ)
    (hβ1 : 1000000 ≤ β)
    (hw24 : 24 ≤ wEff)
    (hbCell_le : bCell ≤ wEff)
    (hlogS_le : 2 * Nat.clog 2 ((K * C) * N + 1) ≤ wEff)
    (hβwEff : wEff ≤ β)
    (hβT : 1000000 * 21 ^ d * T' ≤ β)
    (hKB : K * B_cc ≤ T' * N)
    (hB_cat : ((Nat.clog 2 K + M_ram : ℕ) : ℝ) ≤ (N : ℝ) / (β : ℝ) ^ dParam d 0 1)
    (hβN : β ^ depthExp d ≤ N)
    (hβU : (N : ℝ) * ((K * C : ℕ) : ℝ) ^ d * (1 + δ * (2 : ℝ) ^ u / (N : ℝ)) *
      (β : ℝ) ^ depthExp d ≤ (2 : ℝ) ^ u)
    (D : Fin K → IOMembershipStructure u bCell (C * N) M_ram)
    (M_init : Fin K → Mem bCell (C * N))
    (c_init : Fin K → Fin (2 ^ M_ram)) :
    ∃ ks : List (Fin (2 ^ u)),
      ks.Nodup ∧ ks.length ≤ N ∧
      ∀ i : Fin K, ¬ IsIOGoodOnInserts (D i) (M_init i) (c_init i) d δ B_cc ks := by
  by_contra hAll
  push Not at hAll
  let st := mkDecEnsembleCacheStruct hK d D
  let Λ₀ : ℝ := 1 + δ * (2 : ℝ) ^ u / (N : ℝ)
  have hΛ₀ : 1 ≤ Λ₀ := by
    have : 0 ≤ δ * (2 : ℝ) ^ u / (N : ℝ) := by positivity
    linarith
  let runBank : Fin K → List (Batch u) → IOFrzState u bCell (C * N) M_ram := fun i H =>
    ioFrzRun (D i) d δ B_cc (ioFrzInit (D i) (M_init i) (c_init i) d δ) H.flatten
  have hGoodValid : ∀ (H : List (Batch u)) (i : Fin K),
      IsValidBatchSeqFrom Finset.univ ∅ H → totalOps H ≤ N →
      IsIOGoodOnInserts (D i) (M_init i) (c_init i) d δ B_cc H.flatten →
      st.IsValidState N Λ₀ (seqSetState ∅ H)
        (concatMem (fun j => (runBank j H).mem))
        (finProdFinEquiv (i, (runBank i H).cache)) := by
    intro H i hval hops hgood
    obtain ⟨_, _, hset⟩ := dec_flatten_valid_batch_seq Finset.univ ∅ H hval
    rw [Finset.empty_union] at hset
    have hrun := ioFrzRun_eq_of_good (D i) (M_init i) (c_init i) d δ B_cc H.flatten hgood
    have hgi := hgood.1 H.flatten.length le_rfl
    rw [List.take_length] at hgi
    have hcardX : (seqSetState ∅ H).card ≤ N := by
      rw [← hset]
      exact le_trans (List.toFinset_card_le _) (by rw [dec_flatten_len_eq_totalOps]; exact hops)
    have hro := io_roTree_amq_valid_of_isDeltaValid (δ := δ) (by omega) hcardX
      (by rw [← hset]; exact hgi.1) hgi.2
    have heval : ∀ x : Fin (2 ^ u),
        (st.rtree (finProdFinEquiv (i, (runBank i H).cache)) x).eval
          (concatMem (fun j => (runBank j H).mem)) =
        (extractIOROTree d ((D i).tree (execIOSeqFrom (D i) (M_init i) (c_init i) ∅
          (H.flatten.map Op.insert)).2.1 (.lookup x))).eval
          (execIOSeqFrom (D i) (M_init i) (c_init i) ∅ (H.flatten.map Op.insert)).1 := by
      intro x
      dsimp only [st, mkDecEnsembleCacheStruct]
      rw [Equiv.symm_apply_apply, shiftROTree_eval_concatMem, hrun.2.1, hrun.2.2.1]
    refine ⟨fun x hx => ?_, ?_⟩
    · rw [heval x]
      exact hro.1 x (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1, Finset.mem_univ x⟩)
    · have hfilt :
          (st.active (finProdFinEquiv (i, (runBank i H).cache))).filter
            (fun x => (st.rtree (finProdFinEquiv (i, (runBank i H).cache)) x).eval
              (concatMem (fun j => (runBank j H).mem)) = true) =
          Finset.univ.filter (fun x =>
            (extractIOROTree d ((D i).tree (execIOSeqFrom (D i) (M_init i) (c_init i) ∅
              (H.flatten.map Op.insert)).2.1 (.lookup x))).eval
              (execIOSeqFrom (D i) (M_init i) (c_init i) ∅ (H.flatten.map Op.insert)).1 = true) := by
        ext x
        have hact : st.active (finProdFinEquiv (i, (runBank i H).cache)) = Finset.univ := rfl
        rw [hact]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact Iff.of_eq (congrArg (· = true) (heval x))
      rw [hfilt]
      exact hro.2
  have hInitEx : ∃ i₀ : Fin K, IsIOGoodOnInserts (D i₀) (M_init i₀) (c_init i₀) d δ B_cc [] :=
    hAll [] List.nodup_nil (Nat.zero_le N)
  let i₀ : Fin K := Classical.choose hInitEx
  have hi₀ : IsIOGoodOnInserts (D i₀) (M_init i₀) (c_init i₀) d δ B_cc [] :=
    Classical.choose_spec hInitEx
  let M₀ : Mem bCell ((K * C) * N) := concatMem M_init
  let v₀ : Fin st.numCache := finProdFinEquiv (i₀, c_init i₀)
  have hInitValid : st.IsValidState N Λ₀ ∅ M₀ v₀ := by
    have h := hGoodValid [] i₀ trivial (by simp) hi₀
    have hmEq : (fun j => (runBank j []).mem) = M_init := rfl
    have hcEq : (runBank i₀ []).cache = c_init i₀ := rfl
    simpa [M₀, v₀, hmEq, hcEq, seqSetState] using h
  let pickCache : List (Batch u) → Fin st.numCache := fun H =>
    if h : ∃ i : Fin K, IsIOGoodOnInserts (D i) (M_init i) (c_init i) d δ B_cc H.flatten then
      let i := Classical.choose h
      finProdFinEquiv (i, (runBank i H).cache)
    else v₀
  let stepCost : List (Batch u) → ℕ := fun H =>
    if H = [] then 0
    else ∑ j : Fin K, ((runBank j H).cost - (runBank j H.dropLast).cost)
  let stepFn : List (Batch u) → Mem bCell ((K * C) * N) × Fin st.numCache × ℕ := fun H =>
    (concatMem (fun j => (runBank j H).mem), pickCache H, stepCost H)
  have hRunProps : ∀ (j : Fin K) (H₁ H₂ : List (Batch u)),
      (runBank j H₁).cost ≤ B_cc ∧
      (runBank j H₁).cost ≤ (runBank j (H₁ ++ H₂)).cost ∧
      Internal.hammingDist (runBank j H₁).mem (runBank j (H₁ ++ H₂)).mem ≤
        (runBank j (H₁ ++ H₂)).cost - (runBank j H₁).cost := by
    intro j H₁ H₂
    have h1 := ioFrzRun_props (D j) d δ B_cc
      (ioFrzInit (D j) (M_init j) (c_init j) d δ) H₁.flatten (Nat.zero_le B_cc)
    have h2 := ioFrzRun_props (D j) d δ B_cc (runBank j H₁) H₂.flatten h1.1
    refine ⟨h1.1, ?_, ?_⟩
    · have happ : runBank j (H₁ ++ H₂) = ioFrzRun (D j) d δ B_cc (runBank j H₁) H₂.flatten := by
        simp [runBank, List.flatten_append, ioFrzRun_append]
      rw [happ]; exact h2.2.1
    · have happ : runBank j (H₁ ++ H₂) = ioFrzRun (D j) d δ B_cc (runBank j H₁) H₂.flatten := by
        simp [runBank, List.flatten_append, ioFrzRun_append]
      rw [happ]; exact h2.2.2.1
  have hStepDist : ∀ H : List (Batch u), IsValidBatchSeq Finset.univ ∅ N H →
      ∀ i : ℕ, 1 ≤ i → i ≤ H.length →
        Internal.hammingDist (if i = 1 then M₀ else (stepFn (H.take (i - 1))).1)
          (stepFn (H.take i)).1 ≤ (stepFn (H.take i)).2.2 := by
    intro H _ i hi1 hi2
    have hprev : (if i = 1 then M₀ else (stepFn (H.take (i - 1))).1) =
        concatMem (fun j => (runBank j (H.take (i - 1))).mem) := by
      split_ifs with h
      · subst h; rfl
      · rfl
    rw [hprev]
    have hlt : i - 1 < H.length := by omega
    have htake : H.take i = H.take (i - 1) ++ [H[i - 1]] := by
      conv_lhs => rw [show i = (i - 1) + 1 by omega]
      exact List.take_succ_eq_append_getElem hlt
    have hne : H.take i ≠ [] := by rw [htake]; exact List.append_ne_nil_of_right_ne_nil _ (by simp)
    have hdl : (H.take i).dropLast = H.take (i - 1) := by rw [htake, List.dropLast_concat]
    have hsc : (stepFn (H.take i)).2.2 =
        ∑ j : Fin K, ((runBank j (H.take i)).cost - (runBank j (H.take (i - 1))).cost) := by
      dsimp only [stepFn, stepCost]
      rw [ite_eq_right hne, hdl]
    rw [hsc]
    dsimp only [stepFn]
    rw [hammingDist_concatMem]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [htake]
    exact (hRunProps j (H.take (i - 1)) [H[i - 1]]).2.2
  let P : DecOnlinePlayer st ∅ N M₀ v₀ := ⟨stepFn, hStepDist⟩
  have hKC1 : 1 ≤ K * C := Nat.mul_pos (by omega) (by omega)
  have hN'lo : (N : ℝ) / (β : ℝ) ^ (1 : ℕ) ≤ (N : ℝ) := by
    rw [pow_one]
    exact div_le_self (Nat.cast_nonneg N) (by exact_mod_cast (show 1 ≤ β by omega))
  obtain ⟨H, hHval, _hHlen, hHwin⟩ :=
    dec_inductive_depth_lower_bound d (C := K * C) (kC := 0) (T' := T')
      (a := 0) (b := 1) (c := 0) (lam := 0) (β := β) (Λ₀ := Λ₀)
      hN hKC1 hT' hβ1 hw24 hbCell_le hlogS_le hβwEff hβT hΛ₀ hβN
      (by simpa [Nat.zero_add, depthExp, Λ₀] using hβU)
      st N Λ₀ (by omega) hN'lo le_rfl (by simp) le_rfl
      hB_cat hΛ₀ (by simp) (by simp) ∅ (by simp) M₀ v₀ hInitValid P
  rcases hHwin with ⟨i, hi1, hi2, hnv⟩ | hcost_gt
  · have htake_val : IsValidBatchSeqFrom Finset.univ ∅ (H.take i) :=
      dec_isValidBatchSeqFrom_take Finset.univ ∅ H hHval.2.2 i
    have htake_ops : totalOps (H.take i) ≤ N :=
      le_trans (io_totalOps_take_le H i) hHval.2.1
    obtain ⟨hnd, _, _⟩ := dec_flatten_valid_batch_seq Finset.univ ∅ (H.take i) htake_val
    have hlen_fl : (H.take i).flatten.length ≤ N := by
      rw [dec_flatten_len_eq_totalOps]; exact htake_ops
    have hex : ∃ j : Fin K, IsIOGoodOnInserts (D j) (M_init j) (c_init j) d δ B_cc
        (H.take i).flatten := hAll (H.take i).flatten hnd hlen_fl
    have hne : H.take i ≠ [] := by
      intro h0; have := congrArg List.length h0
      rw [List.length_take_of_le hi2] at this; simp at this; omega
    have hmem : P.memOf (H.take i) = concatMem (fun j => (runBank j (H.take i)).mem) := by
      simp [DecOnlinePlayer.memOf, hne, P, stepFn]
    have hcache : P.cacheOf (H.take i) =
        finProdFinEquiv (Classical.choose hex, (runBank (Classical.choose hex) (H.take i)).cache) := by
      change (if H.take i = [] then v₀ else pickCache (H.take i)) = _
      rw [ite_eq_right hne]
      exact dite_eq_left hex
    rw [hmem, hcache] at hnv
    exact hnv (hGoodValid (H.take i) (Classical.choose hex) htake_val htake_ops
      (Classical.choose_spec hex))
  · have htelescope : ∀ k : ℕ, k ≤ H.length →
        ∑ m ∈ Finset.range k, (stepFn (H.take (m + 1))).2.2 =
          ∑ j : Fin K, (runBank j (H.take k)).cost := by
      intro k hk
      induction k with
      | zero => simp [runBank, ioFrzRun, ioFrzInit]
      | succ k ih =>
          rw [Finset.sum_range_succ, ih (by omega)]
          have htake : H.take (k + 1) = H.take k ++ [H[k]] :=
            List.take_succ_eq_append_getElem (by omega)
          have hne : H.take (k + 1) ≠ [] := by
            rw [htake]; exact List.append_ne_nil_of_right_ne_nil _ (by simp)
          have hdl : (H.take (k + 1)).dropLast = H.take k := by
            rw [htake, List.dropLast_concat]
          have hsc : (stepFn (H.take (k + 1))).2.2 =
              ∑ j : Fin K, ((runBank j (H.take (k + 1))).cost - (runBank j (H.take k)).cost) := by
            dsimp only [stepFn, stepCost]
            rw [ite_eq_right hne, hdl]
          rw [hsc, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hmono := (hRunProps j (H.take k) [H[k]]).2.1
          rw [← htake] at hmono
          omega
    have hcost_le : P.totalCost H ≤ K * B_cc := by
      have htot := htelescope H.length le_rfl
      rw [List.take_length] at htot
      change (∑ m ∈ Finset.range H.length, (stepFn (H.take (m + 1))).2.2) ≤ K * B_cc
      rw [htot]
      calc ∑ j : Fin K, (runBank j H).cost
          ≤ ∑ _j : Fin K, B_cc :=
            Finset.sum_le_sum fun j _ => (hRunProps j H []).1
        _ = K * B_cc := by simp
    omega

/-! ## 3. Proposition 8.1(2)–(3): Decoupled Worst-Case & Amortized I/O Drivers -/

/-- **Proposition 8.1(2) (Worst-case `L`-I/O lookup / block-change driver with internal RAM):**
Specializes `dec_ensemble_io_cell_changes` to `K = 1`. -/
theorem dec_worst_case_io_lower_bound
    (N u bCell wEff C L T' β M_ram : ℕ) (δ : ℝ)
    (hN : 16 ≤ N)
    (hC : 1 ≤ C)
    (hT' : 1 ≤ T')
    (hδ : 0 ≤ δ)
    (hβ1 : 1000000 ≤ β)
    (hw24 : 24 ≤ wEff)
    (hbCell_le : bCell ≤ wEff)
    (hlogS_le : 2 * Nat.clog 2 (C * N + 1) ≤ wEff)
    (hβwEff : wEff ≤ β)
    (hβT : 1000000 * 21 ^ L * T' ≤ β)
    (hMram : (M_ram : ℝ) ≤ (N : ℝ) / (β : ℝ) ^ dParam L 0 1)
    (hβN : β ^ depthExp L ≤ N)
    (hβU : (N : ℝ) * (C : ℝ) ^ L * (1 + δ * (2 : ℝ) ^ u / (N : ℝ)) *
      (β : ℝ) ^ depthExp L ≤ (2 : ℝ) ^ u)
    (D : IOMembershipStructure u bCell (C * N) M_ram)
    (M_init : Mem bCell (C * N)) (c_init : Fin (2 ^ M_ram)) :
    ∃ ks : List (Fin (2 ^ u)),
      ks.Nodup ∧ ks.length ≤ N ∧ ¬ IsIOGoodOnInserts D M_init c_init L δ (T' * N) ks := by
  have hlog1 : Nat.clog 2 1 = 0 := by simp
  obtain ⟨ks, hnd, hlen, hbad⟩ :=
    dec_ensemble_io_cell_changes N u bCell wEff 1 C L T' (T' * N) β M_ram δ
      hN le_rfl hC hT' hδ hβ1 hw24 hbCell_le (by simpa using hlogS_le) hβwEff hβT
      (by simp) (by simpa [hlog1] using hMram) hβN (by simpa using hβU)
      (fun _ => D) (fun _ => M_init) (fun _ => c_init)
  exact ⟨ks, hnd, hlen, hbad ⟨0, Nat.zero_lt_one⟩⟩

/-- **Proposition 8.1(3) (Asymmetric amortized I/O driver with mutable internal RAM `M_ram`):**
Combines `io_amortized_clean_amq_reduction` with `dec_inductive_depth_lower_bound`. -/
theorem dec_amortized_io_lower_bound
    (N u bCell wEff C L N' T' β M_ram : ℕ) (δ tu tq : ℝ)
    (hN : 16 ≤ N)
    (hC : 1 ≤ C)
    (hL : 1 ≤ L)
    (hN'pos : 1 ≤ N')
    (hN'hi : N' ≤ N - 1)
    (hN'lo : (N : ℝ) / (β : ℝ) ≤ (N' : ℝ))
    (hT' : 1 ≤ T')
    (hδ : 0 ≤ δ)
    (htu0 : 0 ≤ tu)
    (htq0 : 0 ≤ tq)
    (hAmp : tu * (N' : ℝ) + tq * (N : ℝ) < ((L + 1 : ℕ) : ℝ) * (N : ℝ))
    (hCost : ∀ mu mq : ℕ, mu ≤ N' → mu + mq ≤ 2 * N - 2 →
      tu * (mu : ℝ) + tq * (mq : ℝ) ≤ (T' : ℝ) * (N' : ℝ))
    (hβ1 : 1000000 ≤ β)
    (hw24 : 24 ≤ wEff)
    (hbCell_le : bCell ≤ wEff)
    (hlogS_le : 2 * Nat.clog 2 (C * N + 1) ≤ wEff)
    (hβwEff : wEff ≤ β)
    (hβT : 1000000 * 21 ^ L * T' ≤ β)
    (hMram : (M_ram : ℝ) ≤ (N : ℝ) / (β : ℝ) ^ dParam L 0 1)
    (hβN : β ^ depthExp L ≤ N)
    (hβU : (N : ℝ) * (C : ℝ) ^ L * (1 + δ * (2 : ℝ) ^ u / (N : ℝ)) *
      (β : ℝ) ^ depthExp L ≤ (2 : ℝ) ^ u)
    (D : IOMembershipStructure u bCell (C * N) M_ram)
    (M_init : Mem bCell (C * N)) (c_init : Fin (2 ^ M_ram)) :
    ∃ seq : List (Op u),
      IsValidSeq N u seq ∧
      IsDeleteFreeDistinct seq ∧
      N ≤ seq.length ∧ seq.length ≤ 2 * N ∧
      ¬ CorrectlyExecutesIODeltaAMQAsymmetricFrom D M_init c_init δ seq tu tq := by
  by_contra hAll
  push Not at hAll
  obtain ⟨M₀, v₀, P, hInitValid, hPlay⟩ :=
    io_amortized_clean_amq_reduction N L N' hN hL hN'pos hN'hi δ tu tq htu0 htq0 hAmp T' hCost
      D M_init c_init hAll
  let Λ₀ : ℝ := 1 + δ * (2 : ℝ) ^ u / (N : ℝ)
  have hΛ₀ : 1 ≤ Λ₀ := by
    have : 0 ≤ δ * (2 : ℝ) ^ u / (N : ℝ) := by positivity
    linarith
  obtain ⟨H, hHval, _hHlen, hHwin⟩ :=
    dec_inductive_depth_lower_bound L (C := C) (kC := 0) (T' := T')
      (a := 0) (b := 1) (c := 0) (lam := 0) (β := β) (Λ₀ := Λ₀)
      hN hC hT' hβ1 hw24 hbCell_le hlogS_le hβwEff hβT hΛ₀ hβN
      (by simpa [Nat.zero_add, depthExp, Λ₀] using hβU)
      (mkIOCacheStruct L D) N' Λ₀ hN'pos (by simpa [pow_one] using hN'lo) (by omega)
      (by simp) le_rfl hMram hΛ₀ (by simp) (by simp) ∅ (by simp; omega) M₀ v₀ hInitValid P
  obtain ⟨hAllValid, hCostLe⟩ := hPlay H hHval
  rcases hHwin with ⟨i, hi1, hi2, hnv⟩ | hcost_gt
  · exact hnv (hAllValid i hi1 hi2)
  · omega

/-- Symmetric amortized I/O driver (`tu = tq = T`, `L = 2 * T`, `N' = N - 1`, `T' = 2 * T`). -/
theorem dec_symmetric_amortized_io_lower_bound
    (N u bCell wEff C T β M_ram : ℕ) (δ : ℝ)
    (hN : 16 ≤ N)
    (hC : 1 ≤ C)
    (hT : 1 ≤ T)
    (hδ : 0 ≤ δ)
    (hβ1 : 1000000 ≤ β)
    (hw24 : 24 ≤ wEff)
    (hbCell_le : bCell ≤ wEff)
    (hlogS_le : 2 * Nat.clog 2 (C * N + 1) ≤ wEff)
    (hβwEff : wEff ≤ β)
    (hβT : 1000000 * 21 ^ (2 * T) * (2 * T) ≤ β)
    (hMram : (M_ram : ℝ) ≤ (N : ℝ) / (β : ℝ) ^ dParam (2 * T) 0 1)
    (hβN : β ^ depthExp (2 * T) ≤ N)
    (hβU : (N : ℝ) * (C : ℝ) ^ (2 * T) * (1 + δ * (2 : ℝ) ^ u / (N : ℝ)) *
      (β : ℝ) ^ depthExp (2 * T) ≤ (2 : ℝ) ^ u)
    (D : IOMembershipStructure u bCell (C * N) M_ram)
    (M_init : Mem bCell (C * N)) (c_init : Fin (2 ^ M_ram)) :
    ∃ seq : List (Op u),
      IsValidSeq N u seq ∧
      IsDeleteFreeDistinct seq ∧
      N ≤ seq.length ∧ seq.length ≤ 2 * N ∧
      ¬ CorrectlyExecutesIODeltaAMQWithinAmortizedFrom D M_init c_init δ seq (T : ℝ) := by
  by_contra hAll
  push Not at hAll
  obtain ⟨M₀, v₀, P, hInitValid, hPlay⟩ :=
    io_symmetric_clean_amq_reduction N T hN hT δ D M_init c_init hAll
  let Λ₀ : ℝ := 1 + δ * (2 : ℝ) ^ u / (N : ℝ)
  have hΛ₀ : 1 ≤ Λ₀ := by
    have : 0 ≤ δ * (2 : ℝ) ^ u / (N : ℝ) := by positivity
    linarith
  have hN'lo : (N : ℝ) / (β : ℝ) ^ (1 : ℕ) ≤ ((N - 1 : ℕ) : ℝ) := by
    rw [pow_one, div_le_iff₀ (by positivity)]
    have hnat : N ≤ (N - 1) * β :=
      le_trans (show N ≤ (N - 1) * 2 by omega) (Nat.mul_le_mul_left _ (by omega))
    exact_mod_cast hnat
  obtain ⟨H, hHval, _hHlen, hHwin⟩ :=
    dec_inductive_depth_lower_bound (2 * T) (C := C) (kC := 0) (T' := 2 * T)
      (a := 0) (b := 1) (c := 0) (lam := 0) (β := β) (Λ₀ := Λ₀)
      hN hC (by omega) hβ1 hw24 hbCell_le hlogS_le hβwEff hβT hΛ₀ hβN
      (by simpa [Nat.zero_add, depthExp, Λ₀] using hβU)
      (mkIOCacheStruct (2 * T) D) (N - 1) Λ₀ (by omega) hN'lo (by omega)
      (by simp) le_rfl hMram hΛ₀ (by simp) (by simp) ∅ (by simp) M₀ v₀ hInitValid P
  obtain ⟨hAllValid, hCostLe⟩ := hPlay H hHval
  rcases hHwin with ⟨i, hi1, hi2, hnv⟩ | hcost_gt
  · exact hnv (hAllValid i hi1 hi2)
  · omega

/-! ## 4. Theorem 7(a): Unified Decoupled Amortized Lower Bound -/

/-- **Theorem 7(a) (Unified decoupled amortized lower bound — sub-exponential space, unbounded keys,
free mutable internal RAM `M_ram ≤ √N`, exact and `δ`-AMQ):**
Matches `PROOF.md` §8.3 Theorem 7(a) verbatim. -/
theorem thm7a_decoupled_amortized_lower_bound
    (N u bCell S M_ram T : ℕ) (δ : ℝ)
    (hN : 16 ≤ N)
    (_hu : 1 ≤ u)
    (_hbCell : 1 ≤ bCell)
    (_hS : 1 ≤ S)
    (hMram : (M_ram : ℝ) ≤ Real.sqrt (N : ℝ))
    (hδ0 : 0 ≤ δ)
    (_hδ1 : δ < 1)
    (hT : 1 ≤ T)
    (hRcell :
      let C : ℕ := max 1 (Nat.ceil ((S : ℝ) / (N : ℝ)))
      let W_eff : ℕ := effWidth bCell (C * N)
      (2 : ℝ) ^ (64 : ℕ) ≤
        min (Real.logb 2 (N : ℝ)) (decHeadroom N u δ) / Real.logb 2 (W_eff : ℝ))
    (D : IOMembershipStructure u bCell S M_ram)
    (M_init : Mem bCell S) (c_init : Fin (2 ^ M_ram))
    (hD : ∀ seq : List (Op u),
      IsValidSeq N u seq → IsDeleteFreeDistinct seq →
      N ≤ seq.length → seq.length ≤ 2 * N →
      CorrectlyExecutesIODeltaAMQWithinAmortizedFrom D M_init c_init δ seq (T : ℝ)) :
    let C : ℕ := max 1 (Nat.ceil ((S : ℝ) / (N : ℝ)))
    let W_eff : ℕ := effWidth bCell (C * N)
    let R_cell : ℝ := min (Real.logb 2 (N : ℝ)) (decHeadroom N u δ) / Real.logb 2 (W_eff : ℝ)
    let R_space : ℝ := decHeadroom N u δ / max 1 (Real.logb 2 (C : ℝ))
    min ((1 / 4 : ℝ) * Real.logb 2 (Real.logb 2 R_cell) - 2) ((1 / 4 : ℝ) * R_space) < (T : ℝ) := by
  dsimp only
  set C : ℕ := max 1 (Nat.ceil ((S : ℝ) / (N : ℝ)))
  set W_eff : ℕ := effWidth bCell (C * N)
  set H : ℝ := decHeadroom N u δ
  set R_cell : ℝ := min (Real.logb 2 (N : ℝ)) H / Real.logb 2 (W_eff : ℝ)
  set R_space : ℝ := H / max 1 (Real.logb 2 (C : ℝ))
  have hC1 : 1 ≤ C := le_max_left 1 _
  have hSC : S ≤ C * N := ceil_div_le_mul (by omega)
  have hW24 : 24 ≤ W_eff := twentyfour_le_effWidth bCell (C * N)
  have hlogW_gt4 : (4 : ℝ) < Real.logb 2 (W_eff : ℝ) := by
    have h16 : (16 : ℝ) < (W_eff : ℝ) := by exact_mod_cast (show 16 < W_eff by omega)
    have hlt := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by norm_num) h16
    have h16eq : Real.logb 2 (16 : ℝ) = 4 := by
      rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, logb_two_pow_nat_dec]; norm_num
    linarith
  have hlogW_pos : 0 < Real.logb 2 (W_eff : ℝ) := by linarith
  have hRcell_pos : 0 < R_cell := lt_of_lt_of_le (by positivity) hRcell
  have hmin_eq : R_cell * Real.logb 2 (W_eff : ℝ) = min (Real.logb 2 (N : ℝ)) H :=
    div_mul_cancel₀ _ hlogW_pos.ne'
  by_contra hle
  push Not at hle
  obtain ⟨hT_cell, hT_space⟩ := le_min_iff.mp hle
  set x : ℝ := Real.logb 2 R_cell
  have hx64 : (64 : ℝ) ≤ x := by
    calc (64 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (64 : ℕ)) := (logb_two_pow_nat_dec 64).symm
      _ ≤ Real.logb 2 R_cell := Real.logb_le_logb_of_le (by norm_num) (by positivity) hRcell
  have hxpos : 0 < x := by linarith
  have h2R_x : (2 : ℝ) ^ x = R_cell := Real.rpow_logb (by norm_num) (by norm_num) hRcell_pos
  have hsqrt_le : Real.sqrt x ≤ x / 8 := by
    have h8 : (8 : ℝ) ≤ Real.sqrt x := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 8)]
      exact Real.sqrt_le_sqrt (by linarith)
    have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hxpos.le
    nlinarith
  have h4T_le : ((4 ^ T : ℕ) : ℝ) ≤ Real.sqrt x / 16 := by
    have h2T4 : (2 * (T : ℝ) + 4) ≤ (1 / 2 : ℝ) * Real.logb 2 x := by linarith
    have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) h2T4
    have hlhs : (2 : ℝ) ^ (2 * (T : ℝ) + 4) = 16 * ((4 ^ T : ℕ) : ℝ) := by
      have h1 : (2 : ℝ) ^ (2 * (T : ℝ) + 4) = (2 : ℝ) ^ ((2 * T + 4 : ℕ) : ℝ) := by
        congr 1; push_cast; ring
      rw [h1, Real.rpow_natCast, pow_add, show (2 : ℝ) ^ (4 : ℕ) = 16 by norm_num,
        pow_mul, show (2 : ℝ) ^ (2 : ℕ) = 4 by norm_num]
      push_cast; ring
    have hrhs : (2 : ℝ) ^ ((1 / 2 : ℝ) * Real.logb 2 x) = Real.sqrt x := by
      rw [mul_comm, Real.rpow_mul (by norm_num),
        Real.rpow_logb (by norm_num) (by norm_num) hxpos, ← Real.sqrt_eq_rpow]
    linarith
  have hE_le : ((depthExp (2 * T) : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((7 / 128 : ℝ) * x) := by
    have hnat : depthExp (2 * T) ≤ 2 ^ (7 * 4 ^ T) := by
      have h1 := depthExp_le_thm (2 * T)
      have h2 : 128 ^ (2 ^ (2 * T)) = 2 ^ (7 * 4 ^ T) := by
        rw [show 128 = 2 ^ 7 by norm_num, ← pow_mul]
        congr 1
        rw [pow_mul (2 : ℕ) 2 T, show 2 ^ 2 = 4 by norm_num]
      exact h2 ▸ h1
    have hcast : ((depthExp (2 * T) : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((7 * 4 ^ T : ℕ) : ℝ) := by
      rw [Real.rpow_natCast]; exact_mod_cast hnat
    have h4T_eq : ((4 ^ T : ℕ) : ℝ) = (4 : ℝ) ^ T := by push_cast; rfl
    have hexp : ((7 * 4 ^ T : ℕ) : ℝ) ≤ (7 / 128 : ℝ) * x := by
      push_cast; linarith
    exact le_trans hcast (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp)
  let β₁ : ℕ := 1000000 * 21 ^ (2 * T) * (2 * T)
  let β : ℕ := max β₁ W_eff
  have hβ1 : 1000000 ≤ β := by
    have h1 : 1 ≤ 21 ^ (2 * T) := Nat.one_le_pow _ _ (by norm_num)
    have h2 : 1000000 ≤ β₁ := by
      calc 1000000 = 1000000 * 1 * 1 := by ring
        _ ≤ 1000000 * 21 ^ (2 * T) * (2 * T) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) (by omega)
    exact le_trans h2 (le_max_left _ _)
  have hβ₁_le_pow : β₁ ≤ 2 ^ (30 * T) := by
    have ha : 1000000 ≤ 2 ^ 20 := by norm_num
    have hb : 21 ^ (2 * T) ≤ 2 ^ (9 * T) := by
      calc 21 ^ (2 * T) = (21 ^ 2) ^ T := by rw [pow_mul]
        _ ≤ (2 ^ 9) ^ T := Nat.pow_le_pow_left (by norm_num) T
        _ = 2 ^ (9 * T) := by rw [← pow_mul]
    have hc : 2 * T ≤ 2 ^ T := two_mul_le_two_pow T hT
    calc β₁ = 1000000 * 21 ^ (2 * T) * (2 * T) := rfl
      _ ≤ 2 ^ 20 * 2 ^ (9 * T) * 2 ^ T := Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc
      _ = 2 ^ (20 + 9 * T + T) := by rw [← pow_add, ← pow_add]
      _ ≤ 2 ^ (30 * T) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hElogβ_le :
      ((depthExp (2 * T) : ℕ) : ℝ) * Real.logb 2 (β : ℝ) ≤
        (1 / 2 : ℝ) * min (Real.logb 2 (N : ℝ)) H := by
    rw [← hmin_eq]
    rcases le_total β₁ W_eff with hleβ | hleβ
    · have hβeq : β = W_eff := max_eq_right hleβ
      rw [hβeq]
      have hhalf : ((depthExp (2 * T) : ℕ) : ℝ) ≤ (1 / 2 : ℝ) * R_cell := by
        have h1 : (2 : ℝ) ^ ((7 / 128 : ℝ) * x) ≤ (2 : ℝ) ^ (x - 1) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        have h2 : (2 : ℝ) ^ (x - 1) = (1 / 2 : ℝ) * R_cell := by
          rw [Real.rpow_sub (by norm_num), Real.rpow_one, h2R_x]; ring
        linarith
      nlinarith
    · have hβeq : β = β₁ := max_eq_left hleβ
      rw [hβeq]
      have hlogβ1 : Real.logb 2 (β₁ : ℝ) ≤ 30 * (T : ℝ) := by
        have hpos1 : (0 : ℝ) < (β₁ : ℝ) := by
          have : 1 ≤ β₁ := by
            have := Nat.one_le_pow (2 * T) 21 (by norm_num)
            dsimp [β₁]; nlinarith
          positivity
        calc Real.logb 2 (β₁ : ℝ)
            ≤ Real.logb 2 ((2 : ℝ) ^ (30 * T)) :=
              Real.logb_le_logb_of_le (by norm_num) hpos1 (by exact_mod_cast hβ₁_le_pow)
          _ = ((30 * T : ℕ) : ℝ) := logb_two_pow_nat_dec (30 * T)
          _ = 30 * (T : ℝ) := by push_cast; ring
      have h30T : 30 * (T : ℝ) ≤ (2 : ℝ) ^ (3 + x / 4) := by
        have h1 : 30 * (T : ℝ) ≤ (15 / 2 : ℝ) * Real.logb 2 x := by linarith
        have h2 : Real.logb 2 x ≤ x := logb_two_le_self_of_ge64 hx64
        have h3 : 8 * x ≤ (2 : ℝ) ^ (3 + x / 4) := by
          have h4 := rpow_two_ge_four_mul (t := x / 4) (by linarith)
          rw [Real.rpow_add (by norm_num), show (2 : ℝ) ^ (3 : ℝ) = 8 by norm_num]
          linarith
        linarith
      have hprod : ((depthExp (2 * T) : ℕ) : ℝ) * Real.logb 2 (β₁ : ℝ) ≤
          (1 / 2 : ℝ) * R_cell := by
        have hlog_nn : 0 ≤ Real.logb 2 (β₁ : ℝ) :=
          Real.logb_nonneg (by norm_num) (by
            have : 1 ≤ β₁ := by
              have := Nat.one_le_pow (2 * T) 21 (by norm_num)
              dsimp [β₁]; nlinarith
            exact_mod_cast this)
        calc ((depthExp (2 * T) : ℕ) : ℝ) * Real.logb 2 (β₁ : ℝ)
            ≤ (2 : ℝ) ^ ((7 / 128 : ℝ) * x) * (2 : ℝ) ^ (3 + x / 4) :=
              mul_le_mul hE_le (le_trans hlogβ1 h30T) hlog_nn (by positivity)
          _ = (2 : ℝ) ^ ((39 / 128 : ℝ) * x + 3) := by
              rw [← Real.rpow_add (by norm_num)]; congr 1; ring
          _ ≤ (2 : ℝ) ^ (x - 1) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = (1 / 2 : ℝ) * R_cell := by
              rw [Real.rpow_sub (by norm_num), Real.rpow_one, h2R_x]; ring
      nlinarith
  have hβpos : (0 : ℝ) < (β : ℝ) := by positivity
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hβE_eq : ((β ^ depthExp (2 * T) : ℕ) : ℝ) =
      (2 : ℝ) ^ (((depthExp (2 * T) : ℕ) : ℝ) * Real.logb 2 (β : ℝ)) := by
    push_cast
    rw [mul_comm ((depthExp (2 * T) : ℕ) : ℝ), Real.rpow_mul (by norm_num),
      Real.rpow_logb (by norm_num) (by norm_num) hβpos, Real.rpow_natCast]
  have hβE_le_sqrtN : ((β ^ depthExp (2 * T) : ℕ) : ℝ) ≤ Real.sqrt (N : ℝ) := by
    rw [hβE_eq, Real.sqrt_eq_rpow]
    have hN_half : (N : ℝ) ^ (1 / 2 : ℝ) = (2 : ℝ) ^ ((1 / 2 : ℝ) * Real.logb 2 (N : ℝ)) := by
      rw [mul_comm (1 / 2 : ℝ), Real.rpow_mul (by norm_num),
        Real.rpow_logb (by norm_num) (by norm_num) hNpos]
    rw [hN_half]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    exact le_trans hElogβ_le (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num))
  have hβN : β ^ depthExp (2 * T) ≤ N := by
    have hsq_le : Real.sqrt (N : ℝ) ≤ (N : ℝ) := by
      have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
      nlinarith [Real.sqrt_nonneg (N : ℝ), Real.mul_self_sqrt hNpos.le]
    exact_mod_cast le_trans hβE_le_sqrtN hsq_le
  have hMram_le : (M_ram : ℝ) ≤ (N : ℝ) / (β : ℝ) ^ dParam (2 * T) 0 1 := by
    have hd_le : (β : ℝ) ^ dParam (2 * T) 0 1 ≤ (β : ℝ) ^ depthExp (2 * T) :=
      pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ β by omega)) (dParam_le_eMax (2 * T) 0 1 0 0)
    have hsq_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
    have hdiv : Real.sqrt (N : ℝ) = (N : ℝ) / Real.sqrt (N : ℝ) := by
      rw [eq_div_iff hsq_pos.ne', Real.mul_self_sqrt hNpos.le]
    calc (M_ram : ℝ) ≤ Real.sqrt (N : ℝ) := hMram
      _ = (N : ℝ) / Real.sqrt (N : ℝ) := hdiv
      _ ≤ (N : ℝ) / (β : ℝ) ^ depthExp (2 * T) :=
          div_le_div_of_nonneg_left hNpos.le (by positivity) (by exact_mod_cast hβE_le_sqrtN)
      _ ≤ (N : ℝ) / (β : ℝ) ^ dParam (2 * T) 0 1 :=
          div_le_div_of_nonneg_left hNpos.le (by positivity) hd_le
  have h2TlogC : (2 * (T : ℝ)) * Real.logb 2 (C : ℝ) ≤ (1 / 2 : ℝ) * H := by
    have hmax_pos : 0 < max (1 : ℝ) (Real.logb 2 (C : ℝ)) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have h1 : (T : ℝ) * max 1 (Real.logb 2 (C : ℝ)) ≤ (1 / 4 : ℝ) * H := by
      have hmul := mul_le_mul_of_nonneg_right hT_space hmax_pos.le
      dsimp [R_space] at hmul
      rw [mul_div_assoc', div_mul_cancel₀ _ hmax_pos.ne'] at hmul
      linarith
    have hle : Real.logb 2 (C : ℝ) ≤ max 1 (Real.logb 2 (C : ℝ)) := le_max_right _ _
    have hTnn : 0 ≤ (T : ℝ) := Nat.cast_nonneg T
    nlinarith
  have hβU : (N : ℝ) * (C : ℝ) ^ (2 * T) * (1 + δ * (2 : ℝ) ^ u / (N : ℝ)) *
      (β : ℝ) ^ depthExp (2 * T) ≤ (2 : ℝ) ^ u := by
    have hCpos : (0 : ℝ) < (C : ℝ) := by positivity
    have hC_eq : (C : ℝ) ^ (2 * T) = (2 : ℝ) ^ ((2 * (T : ℝ)) * Real.logb 2 (C : ℝ)) := by
      rw [mul_comm (2 * (T : ℝ)), Real.rpow_mul (by norm_num),
        Real.rpow_logb (by norm_num) (by norm_num) hCpos,
        show (2 * (T : ℝ)) = ((2 * T : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
    have hNΛ := decHeadroom_mul_le (show 1 ≤ N by omega) (u := u) hδ0
    have hElogH : ((depthExp (2 * T) : ℕ) : ℝ) * Real.logb 2 (β : ℝ) ≤ (1 / 2 : ℝ) * H :=
      le_trans hElogβ_le (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num))
    calc (N : ℝ) * (C : ℝ) ^ (2 * T) * (1 + δ * (2 : ℝ) ^ u / (N : ℝ)) *
          (β : ℝ) ^ depthExp (2 * T)
        = ((N : ℝ) * (1 + δ * (2 : ℝ) ^ u / (N : ℝ))) *
            ((C : ℝ) ^ (2 * T) * ((β ^ depthExp (2 * T) : ℕ) : ℝ)) := by push_cast; ring
      _ ≤ (2 : ℝ) ^ ((u : ℝ) - H) *
            ((2 : ℝ) ^ ((2 * (T : ℝ)) * Real.logb 2 (C : ℝ)) *
              (2 : ℝ) ^ (((depthExp (2 * T) : ℕ) : ℝ) * Real.logb 2 (β : ℝ))) := by
          rw [← hC_eq, ← hβE_eq]
          exact mul_le_mul_of_nonneg_right hNΛ (by positivity)
      _ = (2 : ℝ) ^ (((u : ℝ) - H) +
            ((2 * (T : ℝ)) * Real.logb 2 (C : ℝ) +
              ((depthExp (2 * T) : ℕ) : ℝ) * Real.logb 2 (β : ℝ))) := by
          rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
      _ ≤ (2 : ℝ) ^ (u : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = (2 : ℝ) ^ u := Real.rpow_natCast 2 u
  obtain ⟨seq, hval, hdf, hlo, hhi, hbad⟩ :=
    dec_symmetric_amortized_io_lower_bound N u bCell W_eff C T β M_ram δ
      hN hC1 hT hδ0 hβ1 hW24 (bCell_le_effWidth bCell (C * N))
      (two_mul_clog_le_effWidth bCell (C * N)) (le_max_right _ _) (le_max_left _ _)
      hMram_le hβN hβU (embedIOStructure hSC D) (padIOMem hSC M_init) c_init
  rw [correctlyExecutesIODeltaAMQWithinAmortizedFrom_embedIOStructure] at hbad
  exact hbad (hD seq hval hdf hlo hhi)

/-! ## 5. Theorem 7(b): Aggarwal–Vitter External-Memory I/O Lower Bounds -/

/-- **Theorem 7(b)(1) (Aggarwal–Vitter external-memory I/O lower bound, linear block space
`1 ≤ S ≤ N`, `bCell = B_blk * u`, `M_ram ≤ √N`, `δ ∈ [0, 1/N]`):**
Matches `PROOF.md` §8.3 Theorem 7(b)(1) verbatim. -/
theorem thm7b_external_memory_io_linear_blocks
    (N B_blk u S M_ram T : ℕ) (δ : ℝ)
    (hN : 16 ≤ N)
    (hBblk : 1 ≤ B_blk)
    (hu : 2 * Nat.ceil (Real.logb 2 (N : ℝ)) ≤ u)
    (hS1 : 1 ≤ S)
    (hSN : S ≤ N)
    (hMram : (M_ram : ℝ) ≤ Real.sqrt (N : ℝ))
    (hδ0 : 0 ≤ δ)
    (hδN : δ ≤ 1 / (N : ℝ))
    (hT : 1 ≤ T)
    (hQ : (2 : ℝ) ^ (64 : ℕ) ≤
      (Real.logb 2 (N : ℝ) - 1) / Real.logb 2 ((effWidth (B_blk * u) N : ℕ) : ℝ))
    (D : IOMembershipStructure u (B_blk * u) S M_ram)
    (M_init : Mem (B_blk * u) S) (c_init : Fin (2 ^ M_ram))
    (hD : ∀ seq : List (Op u),
      IsValidSeq N u seq → IsDeleteFreeDistinct seq →
      N ≤ seq.length → seq.length ≤ 2 * N →
      CorrectlyExecutesIODeltaAMQWithinAmortizedFrom D M_init c_init δ seq (T : ℝ)) :
    let W_io : ℕ := effWidth (B_blk * u) N
    (1 / 4 : ℝ) * Real.logb 2 (Real.logb 2 ((Real.logb 2 (N : ℝ) - 1) /
      Real.logb 2 (W_io : ℝ))) - 2 < (T : ℝ) := by
  dsimp only
  set W_io : ℕ := effWidth (B_blk * u) N
  have hC1 : max 1 (Nat.ceil ((S : ℝ) / (N : ℝ))) = 1 :=
    ceil_div_eq_one_of_le (by omega) hSN
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hlogN_ge4 : (4 : ℝ) ≤ Real.logb 2 (N : ℝ) := by
    calc (4 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (4 : ℕ)) := (logb_two_pow_nat_dec 4).symm
      _ ≤ Real.logb 2 (N : ℝ) :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity) (by norm_num; exact_mod_cast hN)
  have hu_ge : 2 * Real.logb 2 (N : ℝ) ≤ (u : ℝ) := by
    have hcl : Real.logb 2 (N : ℝ) ≤ (Nat.ceil (Real.logb 2 (N : ℝ)) : ℝ) := Nat.le_ceil _
    have huR : (2 * Nat.ceil (Real.logb 2 (N : ℝ)) : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu
    linarith
  have hu1 : 1 ≤ u := by
    have : (1 : ℝ) ≤ (u : ℝ) := by linarith
    exact_mod_cast this
  have hδ1 : δ < 1 := by
    have : 1 / (N : ℝ) < 1 := by
      rw [div_lt_one hNpos]; exact_mod_cast (show 1 < N by omega)
    linarith
  have hH_ge : Real.logb 2 (N : ℝ) - 1 ≤ decHeadroom N u δ := by
    unfold decHeadroom
    split_ifs with h0
    · linarith
    · push Not at h0
      have hlogδ : Real.logb 2 (N : ℝ) ≤ Real.logb 2 (1 / δ) := by
        have hN_le : (N : ℝ) ≤ 1 / δ := by
          rw [le_div_iff₀ h0]
          have := (le_div_iff₀ hNpos).mp hδN
          linarith
        exact Real.logb_le_logb_of_le (by norm_num) hNpos hN_le
      have hmin : Real.logb 2 (N : ℝ) ≤ min ((u : ℝ) - Real.logb 2 (N : ℝ)) (Real.logb 2 (1 / δ)) :=
        le_min (by linarith) hlogδ
      linarith
  have hW24 : 24 ≤ W_io := twentyfour_le_effWidth (B_blk * u) N
  have hlogW_gt4 : (4 : ℝ) < Real.logb 2 (W_io : ℝ) := by
    have h16 : (16 : ℝ) < (W_io : ℝ) := by exact_mod_cast (show 16 < W_io by omega)
    have hlt := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by norm_num) h16
    have h16eq : Real.logb 2 (16 : ℝ) = 4 := by
      rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, logb_two_pow_nat_dec]; norm_num
    linarith
  have hlogW_pos : 0 < Real.logb 2 (W_io : ℝ) := by linarith
  have hRcell_ge : (Real.logb 2 (N : ℝ) - 1) / Real.logb 2 (W_io : ℝ) ≤
      min (Real.logb 2 (N : ℝ)) (decHeadroom N u δ) / Real.logb 2 (W_io : ℝ) :=
    div_le_div_of_nonneg_right (le_min (by linarith) hH_ge) hlogW_pos.le
  have h7a := thm7a_decoupled_amortized_lower_bound N u (B_blk * u) S M_ram T δ
    hN hu1 (Nat.mul_pos hBblk hu1) hS1 hMram hδ0 hδ1 hT
    (by dsimp only; rw [hC1, one_mul]; exact le_trans hQ hRcell_ge) D M_init c_init hD
  dsimp only at h7a
  rw [hC1, one_mul] at h7a
  set R_cell : ℝ := min (Real.logb 2 (N : ℝ)) (decHeadroom N u δ) / Real.logb 2 (W_io : ℝ)
  have hRcell_ge64 : (2 : ℝ) ^ (64 : ℕ) ≤ R_cell := le_trans hQ hRcell_ge
  have hRcell_lt : R_cell < decHeadroom N u δ := by
    have h1 : R_cell ≤ Real.logb 2 (N : ℝ) / Real.logb 2 (W_io : ℝ) :=
      div_le_div_of_nonneg_right (min_le_left _ _) hlogW_pos.le
    have h2 : Real.logb 2 (N : ℝ) / Real.logb 2 (W_io : ℝ) < Real.logb 2 (N : ℝ) / 4 :=
      div_lt_div_of_pos_left (by linarith) (by norm_num) hlogW_gt4
    linarith
  have hloglog_lt : Real.logb 2 (Real.logb 2 R_cell) < R_cell := by
    have hlogR_ge64 : (64 : ℝ) ≤ Real.logb 2 R_cell := by
      calc (64 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (64 : ℕ)) := (logb_two_pow_nat_dec 64).symm
        _ ≤ Real.logb 2 R_cell := Real.logb_le_logb_of_le (by norm_num) (by positivity) hRcell_ge64
    have h1 : Real.logb 2 (Real.logb 2 R_cell) ≤ Real.logb 2 R_cell :=
      logb_two_le_self_of_ge64 hlogR_ge64
    have h2 : Real.logb 2 R_cell < R_cell := by
      have h64 : (64 : ℝ) ≤ R_cell := le_trans (by norm_num) hRcell_ge64
      have hlt : Real.logb 2 R_cell ≤ R_cell / 2 := by
        have h4 := rpow_two_ge_four_mul (t := R_cell / 2) (by linarith)
        have hle := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by linarith) (by linarith : R_cell ≤ (2 : ℝ) ^ (R_cell / 2))
        rwa [Real.logb_rpow (by norm_num) (by norm_num)] at hle
      linarith
    linarith
  have hRspace_eq : decHeadroom N u δ / max 1 (Real.logb 2 ((1 : ℕ) : ℝ)) = decHeadroom N u δ := by
    simp
  rw [hRspace_eq] at h7a
  have hmin_eq : min ((1 / 4 : ℝ) * Real.logb 2 (Real.logb 2 R_cell) - 2)
      ((1 / 4 : ℝ) * decHeadroom N u δ) =
      (1 / 4 : ℝ) * Real.logb 2 (Real.logb 2 R_cell) - 2 :=
    min_eq_left (by linarith)
  rw [hmin_eq] at h7a
  have hmono :
      Real.logb 2 (Real.logb 2 ((Real.logb 2 (N : ℝ) - 1) / Real.logb 2 (W_io : ℝ))) ≤
        Real.logb 2 (Real.logb 2 R_cell) := by
    have hQpos : 0 < (Real.logb 2 (N : ℝ) - 1) / Real.logb 2 (W_io : ℝ) :=
      lt_of_lt_of_le (by positivity) hQ
    have hlogQ_pos : 0 < Real.logb 2 ((Real.logb 2 (N : ℝ) - 1) / Real.logb 2 (W_io : ℝ)) := by
      have h1 : (64 : ℝ) ≤ Real.logb 2 ((Real.logb 2 (N : ℝ) - 1) / Real.logb 2 (W_io : ℝ)) := by
        calc (64 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (64 : ℕ)) := (logb_two_pow_nat_dec 64).symm
          _ ≤ _ := Real.logb_le_logb_of_le (by norm_num) (by positivity) hQ
      linarith
    exact Real.logb_le_logb_of_le (by norm_num) hlogQ_pos
      (Real.logb_le_logb_of_le (by norm_num) hQpos hRcell_ge)
  linarith

/-! ## 6. Theorem 7(c) & 7(b)(2): Sub-Exponential Space, Unbounded Keys & Poly-Block External Memory -/

private lemma logb_effWidth_div_logb_tendsto_zero
    {bCell S : ℕ → ℕ} {f : ℕ → ℝ}
    (hf_nn : ∀ᶠ N : ℕ in Filter.atTop, 0 ≤ f N)
    (hf_sub : Filter.Tendsto (fun N : ℕ => Real.logb 2 (max 2 (f N)) / Real.logb 2 (N : ℝ))
      Filter.atTop (nhds 0))
    (hb_sub : Filter.Tendsto (fun N : ℕ => Real.logb 2 (max 2 (bCell N : ℝ)) / Real.logb 2 (N : ℝ))
      Filter.atTop (nhds 0))
    (hS_hi : ∀ᶠ N : ℕ in Filter.atTop, (S N : ℝ) ≤ (2 : ℝ) ^ (f N)) :
    Filter.Tendsto
      (fun N : ℕ =>
        let C := max 1 (Nat.ceil ((S N : ℝ) / (N : ℝ)))
        Real.logb 2 ((effWidth (bCell N) (C * N) : ℕ) : ℝ) / Real.logb 2 (N : ℝ))
      Filter.atTop (nhds 0) := by
  have hlogN_top : Filter.Tendsto (fun N : ℕ => Real.logb 2 (N : ℝ)) Filter.atTop Filter.atTop := by
    have hlog_nat : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ)) Filter.atTop Filter.atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hpos : 0 < (Real.log 2)⁻¹ := inv_pos.mpr (Real.log_pos (by norm_num))
    simpa [Real.logb, div_eq_mul_inv] using Filter.Tendsto.atTop_mul_const hpos hlog_nat
  have hloglog_div : Filter.Tendsto
      (fun N : ℕ => Real.logb 2 (Real.logb 2 (N : ℝ)) / Real.logb 2 (N : ℝ))
      Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun x : ℝ => Real.log x / x) Filter.atTop (nhds 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have h2 : Filter.Tendsto (fun N : ℕ => Real.log (Real.logb 2 (N : ℝ)) / Real.logb 2 (N : ℝ))
        Filter.atTop (nhds 0) := h1.comp hlogN_top
    have h3 := h2.div_const (Real.log 2)
    simpa [Real.logb, div_div, mul_comm (Real.log 2), zero_div] using h3
  have hconst_div : Filter.Tendsto (fun N : ℕ => (8 : ℝ) / Real.logb 2 (N : ℝ))
      Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hlogN_top
  have hsum_zero : Filter.Tendsto
      (fun N : ℕ =>
        (8 : ℝ) / Real.logb 2 (N : ℝ) +
        Real.logb 2 (max 2 (bCell N : ℝ)) / Real.logb 2 (N : ℝ) +
        Real.logb 2 (max 2 (f N)) / Real.logb 2 (N : ℝ) +
        Real.logb 2 (Real.logb 2 (N : ℝ)) / Real.logb 2 (N : ℝ))
      Filter.atTop (nhds 0) := by
    have h := ((hconst_div.add hb_sub).add hf_sub).add hloglog_div
    simpa using h
  refine squeeze_zero' ?_ ?_ hsum_zero
  · filter_upwards [Filter.eventually_ge_atTop 16] with N hN
    have hW24 : 24 ≤ effWidth (bCell N) (max 1 (Nat.ceil ((S N : ℝ) / (N : ℝ))) * N) :=
      twentyfour_le_effWidth _ _
    have h1 : 0 ≤ Real.logb 2 ((effWidth (bCell N) (max 1 (Nat.ceil ((S N : ℝ) / (N : ℝ))) * N) : ℕ) : ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ effWidth _ _ by omega))
    have h2 : 0 < Real.logb 2 (N : ℝ) :=
      Real.logb_pos (by norm_num) (by exact_mod_cast (show 1 < N by omega))
    exact div_nonneg h1 h2.le
  · filter_upwards [Filter.eventually_ge_atTop 16, hf_nn, hS_hi] with N hN hfN hSN
    set C : ℕ := max 1 (Nat.ceil ((S N : ℝ) / (N : ℝ)))
    set W : ℕ := effWidth (bCell N) (C * N)
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    have hlogN_ge4 : (4 : ℝ) ≤ Real.logb 2 (N : ℝ) := by
      calc (4 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (4 : ℕ)) := (logb_two_pow_nat_dec 4).symm
        _ ≤ Real.logb 2 (N : ℝ) :=
            Real.logb_le_logb_of_le (by norm_num) (by positivity) (by norm_num; exact_mod_cast hN)
    have hlogN_pos : 0 < Real.logb 2 (N : ℝ) := by linarith
    have hCN_le : ((C * N + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (f N + Real.logb 2 (N : ℝ) + 2) := by
      have hCN : (C : ℝ) * (N : ℝ) ≤ (S N : ℝ) + (N : ℝ) := by
        have hcl : (Nat.ceil ((S N : ℝ) / (N : ℝ)) : ℝ) ≤ (S N : ℝ) / (N : ℝ) + 1 :=
          le_of_lt (Nat.ceil_lt_add_one (by positivity))
        have hC_le : (C : ℝ) ≤ (S N : ℝ) / (N : ℝ) + 1 := by
          dsimp [C]
          rcases le_total 1 (Nat.ceil ((S N : ℝ) / (N : ℝ))) with h | h
          · rw [max_eq_right h]; exact hcl
          · rw [max_eq_left h]; push_cast; linarith [show (0 : ℝ) ≤ (S N : ℝ) / (N : ℝ) by positivity]
        have hm := mul_le_mul_of_nonneg_right hC_le hNpos.le
        have heq : ((S N : ℝ) / (N : ℝ) + 1) * (N : ℝ) = (S N : ℝ) + (N : ℝ) := by
          field_simp [hNpos.ne']
        linarith
      have h2f : (1 : ℝ) ≤ (2 : ℝ) ^ (f N) := Real.one_le_rpow (by norm_num) hfN
      have hN_rpow : (N : ℝ) = (2 : ℝ) ^ (Real.logb 2 (N : ℝ)) :=
        (Real.rpow_logb (by norm_num) (by norm_num) hNpos).symm
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
      have hprod : (S N : ℝ) + (N : ℝ) + 1 ≤ 4 * (2 : ℝ) ^ (f N) * (N : ℝ) := by
        nlinarith
      have hrhs : 4 * (2 : ℝ) ^ (f N) * (N : ℝ) = (2 : ℝ) ^ (f N + Real.logb 2 (N : ℝ) + 2) := by
        conv_lhs => rw [hN_rpow]
        rw [Real.rpow_add (by norm_num), Real.rpow_add (by norm_num),
          show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num]
        ring
      push_cast
      linarith
    have hclog_le : (Nat.clog 2 (C * N + 1) : ℝ) ≤ f N + Real.logb 2 (N : ℝ) + 3 := by
      have hk : Nat.clog 2 (C * N + 1) ≤ Nat.ceil (f N + Real.logb 2 (N : ℝ) + 2) := by
        rw [Nat.clog_le_iff_le_pow (by norm_num)]
        have h1 : ((C * N + 1 : ℕ) : ℝ) ≤ ((2 ^ Nat.ceil (f N + Real.logb 2 (N : ℝ) + 2) : ℕ) : ℝ) := by
          rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
          exact le_trans hCN_le (Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _))
        exact_mod_cast h1
      have h2 : (Nat.ceil (f N + Real.logb 2 (N : ℝ) + 2) : ℝ) ≤ f N + Real.logb 2 (N : ℝ) + 3 := by
        have := Nat.ceil_lt_add_one (by linarith [hfN] : 0 ≤ f N + Real.logb 2 (N : ℝ) + 2)
        linarith
      exact le_trans (by exact_mod_cast hk) h2
    have hW_le : (W : ℝ) ≤ 256 * max 2 (bCell N : ℝ) * max 2 (f N) * Real.logb 2 (N : ℝ) := by
      have hmb : (2 : ℝ) ≤ max 2 (bCell N : ℝ) := le_max_left _ _
      have hmf : (2 : ℝ) ≤ max 2 (f N) := le_max_left _ _
      have hb_le : (bCell N : ℝ) ≤ max 2 (bCell N : ℝ) := le_max_right _ _
      have hf_le : f N ≤ max 2 (f N) := le_max_right _ _
      have hprod_bf : (4 : ℝ) ≤ max 2 (bCell N : ℝ) * max 2 (f N) := by nlinarith
      have hprod_fl : (8 : ℝ) ≤ max 2 (f N) * Real.logb 2 (N : ℝ) := by nlinarith
      have hprod_bl : (8 : ℝ) ≤ max 2 (bCell N : ℝ) * Real.logb 2 (N : ℝ) := by nlinarith
      have hprod_all : (16 : ℝ) ≤ max 2 (bCell N : ℝ) * max 2 (f N) * Real.logb 2 (N : ℝ) := by
        nlinarith
      have hW_def : (W : ℝ) = max (24 : ℝ) (max (bCell N : ℝ) (2 * (Nat.clog 2 (C * N + 1) : ℝ))) := by
        dsimp [W, effWidth]; push_cast; rfl
      rw [hW_def]
      refine max_le ?_ (max_le ?_ ?_)
      · linarith
      · nlinarith
      · have h1 : 2 * (Nat.clog 2 (C * N + 1) : ℝ) ≤ 2 * max 2 (f N) + 2 * Real.logb 2 (N : ℝ) + 6 := by
          linarith
        have h2 : max 2 (f N) ≤ max 2 (bCell N : ℝ) * max 2 (f N) * Real.logb 2 (N : ℝ) := by
          nlinarith
        have h3 : Real.logb 2 (N : ℝ) ≤ max 2 (bCell N : ℝ) * max 2 (f N) * Real.logb 2 (N : ℝ) := by
          nlinarith
        linarith
    have hW_pos : (0 : ℝ) < (W : ℝ) := by
      have := twentyfour_le_effWidth (bCell N) (C * N); positivity
    have hlogW_le : Real.logb 2 (W : ℝ) ≤
        8 + Real.logb 2 (max 2 (bCell N : ℝ)) + Real.logb 2 (max 2 (f N)) +
          Real.logb 2 (Real.logb 2 (N : ℝ)) := by
      have hmb_pos : 0 < max (2 : ℝ) (bCell N : ℝ) := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
      have hmf_pos : 0 < max (2 : ℝ) (f N) := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
      calc Real.logb 2 (W : ℝ)
          ≤ Real.logb 2 (256 * max 2 (bCell N : ℝ) * max 2 (f N) * Real.logb 2 (N : ℝ)) :=
            Real.logb_le_logb_of_le (by norm_num) hW_pos hW_le
        _ = Real.logb 2 256 + Real.logb 2 (max 2 (bCell N : ℝ)) +
            Real.logb 2 (max 2 (f N)) + Real.logb 2 (Real.logb 2 (N : ℝ)) := by
            rw [Real.logb_mul (by positivity) hlogN_pos.ne',
              Real.logb_mul (by positivity) hmf_pos.ne',
              Real.logb_mul (by positivity) hmb_pos.ne']
        _ = 8 + Real.logb 2 (max 2 (bCell N : ℝ)) + Real.logb 2 (max 2 (f N)) +
            Real.logb 2 (Real.logb 2 (N : ℝ)) := by
            rw [show (256 : ℝ) = (2 : ℝ) ^ (8 : ℕ) by norm_num, logb_two_pow_nat_dec]; norm_num
    rw [← add_div, ← add_div, ← add_div]
    exact div_le_div_of_nonneg_right hlogW_le hlogN_pos.le

/-- **Theorem 7(c)(1) (Sub-exponential space & unbounded-key asymptotic impossibility):**
Whenever `S(N) ≤ 2^{f(N)}` with `f(N) = N^{o(1)}`, `bCell(N) = N^{o(1)}`, `u(N) ≥ 2 log₂ N + 1`
with `(u(N) - log₂ N) / max(1, f(N)) → ∞` (**zero upper cutoff on `u(N)`**), and `M_ram(N) ≤ √N`,
no deterministic `(u(N), bCell(N), S(N), M_ram(N))` structure can achieve `O(1)` amortized probes
for exact membership. -/
theorem thm7c_subexponential_space_impossibility
    (u bCell S M_ram : ℕ → ℕ) (f : ℕ → ℝ)
    (hf_nn : ∀ᶠ N : ℕ in Filter.atTop, 0 ≤ f N)
    (hf_sub : Filter.Tendsto (fun N : ℕ => Real.logb 2 (max 2 (f N)) / Real.logb 2 (N : ℝ))
      Filter.atTop (nhds 0))
    (hb_sub : Filter.Tendsto (fun N : ℕ => Real.logb 2 (max 2 (bCell N : ℝ)) / Real.logb 2 (N : ℝ))
      Filter.atTop (nhds 0))
    (hu_dom : Filter.Tendsto (fun N : ℕ => ((u N : ℝ) - Real.logb 2 (N : ℝ)) / max 1 (f N))
      Filter.atTop Filter.atTop)
    (hu_min : ∀ᶠ N : ℕ in Filter.atTop, 2 * Real.logb 2 (N : ℝ) + 1 ≤ (u N : ℝ))
    (hS_lo : ∀ᶠ N : ℕ in Filter.atTop, 1 ≤ S N)
    (hS_hi : ∀ᶠ N : ℕ in Filter.atTop, (S N : ℝ) ≤ (2 : ℝ) ^ (f N))
    (hb_pos : ∀ᶠ N : ℕ in Filter.atTop, 1 ≤ bCell N)
    (hMram : ∀ᶠ N : ℕ in Filter.atTop, (M_ram N : ℝ) ≤ Real.sqrt (N : ℝ)) :
    ∀ T : ℕ, 1 ≤ T →
      ∀ᶠ N in Filter.atTop,
        ∀ (D : IOMembershipStructure (u N) (bCell N) (S N) (M_ram N))
          (M_init : Mem (bCell N) (S N)) (c_init : Fin (2 ^ M_ram N)),
          ∃ seq : List (Op (u N)),
            IsValidSeq N (u N) seq ∧
            IsDeleteFreeDistinct seq ∧
            N ≤ seq.length ∧ seq.length ≤ 2 * N ∧
            ¬ CorrectlyExecutesIODeltaAMQWithinAmortizedFrom D M_init c_init 0 seq (T : ℝ) := by
  intro T hT
  have hlogW_zero := logb_effWidth_div_logb_tendsto_zero hf_nn hf_sub hb_sub hS_hi
  let K₀ : ℝ := (2 : ℝ) ^ ((2 : ℝ) ^ (4 * ((T : ℝ) + 2)))
  have hK₀_pos : (0 : ℝ) < K₀ := Real.rpow_pos_of_pos (by norm_num) _
  have h64_le_K₀ : (2 : ℝ) ^ (64 : ℕ) ≤ K₀ := by
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
    calc ((64 : ℕ) : ℝ) = (2 : ℝ) ^ (6 : ℝ) := by norm_num
      _ ≤ (2 : ℝ) ^ (4 * ((T : ℝ) + 2)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hev_W : ∀ᶠ N in Filter.atTop,
      let C := max 1 (Nat.ceil ((S N : ℝ) / (N : ℝ)))
      Real.logb 2 ((effWidth (bCell N) (C * N) : ℕ) : ℝ) / Real.logb 2 (N : ℝ) < 1 / K₀ :=
    (tendsto_order.mp hlogW_zero).2 (1 / K₀) (div_pos zero_lt_one hK₀_pos)
  have hev_u : ∀ᶠ N in Filter.atTop,
      8 * (T : ℝ) + 4 ≤ ((u N : ℝ) - Real.logb 2 (N : ℝ)) / max 1 (f N) :=
    Filter.tendsto_atTop.mp hu_dom (8 * (T : ℝ) + 4)
  filter_upwards [Filter.eventually_ge_atTop 16, hf_nn, hu_min, hS_lo, hS_hi, hb_pos, hMram,
      hev_W, hev_u] with
      N hN hfN hu_ge hSN_lo hSN_hi hbN hMramN hW_lt hu_rat
  intro D M_init c_init
  by_contra hAll
  push Not at hAll
  set C : ℕ := max 1 (Nat.ceil ((S N : ℝ) / (N : ℝ)))
  set W_eff : ℕ := effWidth (bCell N) (C * N)
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hlogN_ge4 : (4 : ℝ) ≤ Real.logb 2 (N : ℝ) := by
    calc (4 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (4 : ℕ)) := (logb_two_pow_nat_dec 4).symm
      _ ≤ Real.logb 2 (N : ℝ) :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity) (by norm_num; exact_mod_cast hN)
  have hlogW_pos : 0 < Real.logb 2 (W_eff : ℝ) := by
    have := twentyfour_le_effWidth (bCell N) (C * N)
    exact Real.logb_pos (by norm_num) (by exact_mod_cast (show 1 < W_eff by omega))
  have hu1 : 1 ≤ u N := by
    have : (1 : ℝ) ≤ (u N : ℝ) := by linarith
    exact_mod_cast this
  have hH_eq : decHeadroom N (u N) 0 = (u N : ℝ) - Real.logb 2 (N : ℝ) - 1 := by
    simp [decHeadroom]
  have hmin_eq : min (Real.logb 2 (N : ℝ)) (decHeadroom N (u N) 0) = Real.logb 2 (N : ℝ) :=
    min_eq_left (by linarith)
  have hRcell_gt : K₀ < min (Real.logb 2 (N : ℝ)) (decHeadroom N (u N) 0) / Real.logb 2 (W_eff : ℝ) := by
    rw [hmin_eq, lt_div_iff₀ hlogW_pos]
    have h1 := (div_lt_iff₀ (by linarith : 0 < Real.logb 2 (N : ℝ))).mp hW_lt
    have h2 : K₀ * Real.logb 2 (W_eff : ℝ) < K₀ * (1 / K₀ * Real.logb 2 (N : ℝ)) :=
      mul_lt_mul_of_pos_left h1 hK₀_pos
    have h3 : K₀ * (1 / K₀ * Real.logb 2 (N : ℝ)) = Real.logb 2 (N : ℝ) := by
      field_simp [hK₀_pos.ne']
    linarith
  have hRcell_ge64 : (2 : ℝ) ^ (64 : ℕ) ≤
      min (Real.logb 2 (N : ℝ)) (decHeadroom N (u N) 0) / Real.logb 2 (W_eff : ℝ) :=
    le_trans h64_le_K₀ hRcell_gt.le
  have h7a := thm7a_decoupled_amortized_lower_bound N (u N) (bCell N) (S N) (M_ram N) T 0
    hN hu1 hbN hSN_lo hMramN le_rfl zero_lt_one hT hRcell_ge64 D M_init c_init hAll
  dsimp only at h7a
  have hT_lt1 : (T : ℝ) < (1 / 4 : ℝ) * Real.logb 2 (Real.logb 2
      (min (Real.logb 2 (N : ℝ)) (decHeadroom N (u N) 0) / Real.logb 2 (W_eff : ℝ))) - 2 := by
    have hK_gt : (2 : ℝ) ^ ((2 : ℝ) ^ (4 * ((T : ℝ) + 2))) <
        min (Real.logb 2 (N : ℝ)) (decHeadroom N (u N) 0) / Real.logb 2 (W_eff : ℝ) := hRcell_gt
    have hlog1 := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity) hK_gt
    rw [Real.logb_rpow (by norm_num) (by norm_num)] at hlog1
    have hlog2 := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity) hlog1
    rw [Real.logb_rpow (by norm_num) (by norm_num)] at hlog2
    linarith
  have hlogC_le : max (1 : ℝ) (Real.logb 2 (C : ℝ)) ≤ 2 * max 1 (f N) := by
    have hC_le : (C : ℝ) ≤ (2 : ℝ) ^ (f N) := by
      have h1 : (S N : ℝ) / (N : ℝ) ≤ (2 : ℝ) ^ (f N) / 2 := by
        have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 2 ≤ N by omega)
        calc (S N : ℝ) / (N : ℝ) ≤ (2 : ℝ) ^ (f N) / (N : ℝ) :=
              div_le_div_of_nonneg_right hSN_hi hNpos.le
          _ ≤ (2 : ℝ) ^ (f N) / 2 :=
              div_le_div_of_nonneg_left (by positivity) (by norm_num) hN2
      have h2f_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (f N) := Real.one_le_rpow (by norm_num) hfN
      by_cases hSN : S N ≤ N
      · rw [show C = 1 from ceil_div_eq_one_of_le (by omega) hSN]; push_cast; exact h2f_ge1
      · push Not at hSN
        have hcl : (Nat.ceil ((S N : ℝ) / (N : ℝ)) : ℝ) ≤ (2 : ℝ) ^ (f N) / 2 + 1 := by
          have := Nat.ceil_lt_add_one (by positivity : 0 ≤ (S N : ℝ) / (N : ℝ))
          linarith
        have h2f_ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ (f N) := by
          have : (2 : ℝ) ≤ (S N : ℝ) := by exact_mod_cast (show 2 ≤ S N by omega)
          linarith [hSN_hi]
        have hCeq : C = Nat.ceil ((S N : ℝ) / (N : ℝ)) := by
          dsimp [C]; apply max_eq_right
          have hgt1 : (1 : ℝ) < (S N : ℝ) / (N : ℝ) := (one_lt_div hNpos).mpr (by exact_mod_cast hSN)
          have hlt := Nat.le_ceil ((S N : ℝ) / (N : ℝ))
          exact_mod_cast (show (1 : ℝ) ≤ (Nat.ceil ((S N : ℝ) / (N : ℝ)) : ℝ) by linarith)
        rw [hCeq]; linarith
    have hCpos : (0 : ℝ) < (C : ℝ) := by have : 1 ≤ C := le_max_left 1 _; positivity
    have hlogC : Real.logb 2 (C : ℝ) ≤ f N := by
      have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hCpos hC_le
      rwa [Real.logb_rpow (by norm_num) (by norm_num)] at h1
    have h1 : (1 : ℝ) ≤ max 1 (f N) := le_max_left _ _
    have h2 : f N ≤ max 1 (f N) := le_max_right _ _
    exact max_le (by linarith) (by linarith)
  have hT_lt2 : (T : ℝ) < (1 / 4 : ℝ) * (decHeadroom N (u N) 0 / max 1 (Real.logb 2 (C : ℝ))) := by
    have hmf_pos : 0 < max (1 : ℝ) (f N) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hmaxC_pos : 0 < max (1 : ℝ) (Real.logb 2 (C : ℝ)) :=
      lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hu_mul := (le_div_iff₀ hmf_pos).mp hu_rat
    have hH_ge' : (8 * (T : ℝ) + 2) * max 1 (f N) ≤ decHeadroom N (u N) 0 := by
      have h1 : (1 : ℝ) ≤ max 1 (f N) := le_max_left _ _
      rw [hH_eq]
      have hdiff : (8 * (T : ℝ) + 4) * max 1 (f N) - (8 * (T : ℝ) + 2) * max 1 (f N) =
          2 * max 1 (f N) := by ring
      linarith
    have hdiv : 4 * (T : ℝ) + 1 ≤ decHeadroom N (u N) 0 / max 1 (Real.logb 2 (C : ℝ)) := by
      rw [le_div_iff₀ hmaxC_pos]
      have hpos : 0 ≤ 4 * (T : ℝ) + 1 := by positivity
      have hm := mul_le_mul_of_nonneg_left hlogC_le hpos
      linarith
    linarith
  have hmin_gt : (T : ℝ) < min
      ((1 / 4 : ℝ) * Real.logb 2 (Real.logb 2
        (min (Real.logb 2 (N : ℝ)) (decHeadroom N (u N) 0) / Real.logb 2 (W_eff : ℝ))) - 2)
      ((1 / 4 : ℝ) * (decHeadroom N (u N) 0 / max 1 (Real.logb 2 (C : ℝ)))) :=
    lt_min hT_lt1 hT_lt2
  linarith

/-- **Theorem 7(c)(2) (Unbounded keys — zero upper cutoff on `u(N)`):**
For any polynomial space `S(N) ≤ N^c`, any cell width `bCell(N) = N^{o(1)}`, any mutable internal
RAM `M_ram(N) ≤ √N`, and ANY key length `u(N)` with `u(N) / log₂ N → ∞` (including `u(N) = N`,
`u(N) = 2^N`, etc.), no deterministic structure achieves `O(1)` amortized probes. -/
theorem thm7c_unbounded_keys_impossibility
    (c : ℝ) (hc : 1 ≤ c) (u bCell S M_ram : ℕ → ℕ)
    (hb_sub : Filter.Tendsto (fun N : ℕ => Real.logb 2 (max 2 (bCell N : ℝ)) / Real.logb 2 (N : ℝ))
      Filter.atTop (nhds 0))
    (hu_superlog : Filter.Tendsto (fun N : ℕ => (u N : ℝ) / Real.logb 2 (N : ℝ))
      Filter.atTop Filter.atTop)
    (hS_lo : ∀ᶠ N : ℕ in Filter.atTop, 1 ≤ S N)
    (hS_hi : ∀ᶠ N : ℕ in Filter.atTop, (S N : ℝ) ≤ (N : ℝ) ^ c)
    (hb_pos : ∀ᶠ N : ℕ in Filter.atTop, 1 ≤ bCell N)
    (hMram : ∀ᶠ N : ℕ in Filter.atTop, (M_ram N : ℝ) ≤ Real.sqrt (N : ℝ)) :
    ∀ T : ℕ, 1 ≤ T →
      ∀ᶠ N in Filter.atTop,
        ∀ (D : IOMembershipStructure (u N) (bCell N) (S N) (M_ram N))
          (M_init : Mem (bCell N) (S N)) (c_init : Fin (2 ^ M_ram N)),
          ∃ seq : List (Op (u N)),
            IsValidSeq N (u N) seq ∧
            IsDeleteFreeDistinct seq ∧
            N ≤ seq.length ∧ seq.length ≤ 2 * N ∧
            ¬ CorrectlyExecutesIODeltaAMQWithinAmortizedFrom D M_init c_init 0 seq (T : ℝ) := by
  let f : ℕ → ℝ := fun N => max 0 (c * Real.logb 2 (N : ℝ))
  have hf_nn : ∀ᶠ N : ℕ in Filter.atTop, 0 ≤ f N := Filter.Eventually.of_forall fun N => le_max_left 0 _
  have hlogN_top : Filter.Tendsto (fun N : ℕ => Real.logb 2 (N : ℝ)) Filter.atTop Filter.atTop := by
    have hlog_nat : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ)) Filter.atTop Filter.atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    simpa [Real.logb, div_eq_mul_inv] using
      Filter.Tendsto.atTop_mul_const (inv_pos.mpr (Real.log_pos (by norm_num))) hlog_nat
  have hf_sub : Filter.Tendsto (fun N : ℕ => Real.logb 2 (max 2 (f N)) / Real.logb 2 (N : ℝ))
      Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun x : ℝ => Real.log x / x) Filter.atTop (nhds 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have hloglog : Filter.Tendsto
        (fun N : ℕ => Real.logb 2 (Real.logb 2 (N : ℝ)) / Real.logb 2 (N : ℝ))
        Filter.atTop (nhds 0) := by
      simpa [Real.logb, div_div, mul_comm (Real.log 2), zero_div] using
        (h1.comp hlogN_top).div_const (Real.log 2)
    have hconst : Filter.Tendsto
        (fun N : ℕ => Real.logb 2 (max 2 c) / Real.logb 2 (N : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hlogN_top
    refine squeeze_zero' ?_ ?_ (by simpa using hconst.add hloglog)
    · filter_upwards [Filter.eventually_ge_atTop 16] with N hN
      have h1 : 0 ≤ Real.logb 2 (max 2 (f N)) :=
        Real.logb_nonneg (by norm_num) (le_trans (by norm_num) (le_max_left 2 _))
      have h2 : 0 < Real.logb 2 (N : ℝ) :=
        Real.logb_pos (by norm_num) (by exact_mod_cast (show 1 < N by omega))
      exact div_nonneg h1 h2.le
    · filter_upwards [Filter.eventually_ge_atTop 16] with N hN
      have hlogN_ge4 : (4 : ℝ) ≤ Real.logb 2 (N : ℝ) := by
        calc (4 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (4 : ℕ)) := (logb_two_pow_nat_dec 4).symm
          _ ≤ Real.logb 2 (N : ℝ) :=
              Real.logb_le_logb_of_le (by norm_num) (by positivity) (by norm_num; exact_mod_cast hN)
      have hmax_le : max 2 (f N) ≤ max 2 c * Real.logb 2 (N : ℝ) := by
        dsimp [f]
        have h1 : (2 : ℝ) ≤ max 2 c := le_max_left _ _
        have h2 : c ≤ max 2 c := le_max_right _ _
        refine max_le (by nlinarith) (max_le (by positivity) (by nlinarith))
      have hlog_le : Real.logb 2 (max 2 (f N)) ≤
          Real.logb 2 (max 2 c) + Real.logb 2 (Real.logb 2 (N : ℝ)) := by
        have hmc_pos : 0 < max (2 : ℝ) c := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
        calc Real.logb 2 (max 2 (f N))
            ≤ Real.logb 2 (max 2 c * Real.logb 2 (N : ℝ)) :=
              Real.logb_le_logb_of_le (by norm_num)
                (lt_of_lt_of_le (by norm_num) (le_max_left _ _)) hmax_le
          _ = Real.logb 2 (max 2 c) + Real.logb 2 (Real.logb 2 (N : ℝ)) :=
              Real.logb_mul hmc_pos.ne' (by linarith)
      rw [← add_div]
      exact div_le_div_of_nonneg_right hlog_le (by linarith)
  have hu_dom : Filter.Tendsto (fun N : ℕ => ((u N : ℝ) - Real.logb 2 (N : ℝ)) / max 1 (f N))
      Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop]
    intro M
    have hev := Filter.tendsto_atTop.mp hu_superlog (max 0 M * c + 1)
    filter_upwards [Filter.eventually_ge_atTop 16, hev] with N hN huM
    have hlogN_ge4 : (4 : ℝ) ≤ Real.logb 2 (N : ℝ) := by
      calc (4 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (4 : ℕ)) := (logb_two_pow_nat_dec 4).symm
        _ ≤ Real.logb 2 (N : ℝ) :=
            Real.logb_le_logb_of_le (by norm_num) (by positivity) (by norm_num; exact_mod_cast hN)
    have hfeq : max 1 (f N) = c * Real.logb 2 (N : ℝ) := by
      dsimp [f]
      have hge1 : (1 : ℝ) ≤ c * Real.logb 2 (N : ℝ) := by nlinarith
      rw [max_eq_right (by linarith : (0 : ℝ) ≤ c * Real.logb 2 (N : ℝ)), max_eq_right hge1]
    rw [hfeq, le_div_iff₀ (by nlinarith)]
    have h1 := (le_div_iff₀ (by linarith : 0 < Real.logb 2 (N : ℝ))).mp huM
    have hMle : M ≤ max 0 M := le_max_right 0 M
    have hmc : M * c ≤ max 0 M * c := mul_le_mul_of_nonneg_right hMle (by linarith)
    nlinarith
  have hu_min : ∀ᶠ N : ℕ in Filter.atTop, 2 * Real.logb 2 (N : ℝ) + 1 ≤ (u N : ℝ) := by
    have hev := Filter.tendsto_atTop.mp hu_superlog 3
    filter_upwards [Filter.eventually_ge_atTop 16, hev] with N hN h3
    have hlogN_ge4 : (4 : ℝ) ≤ Real.logb 2 (N : ℝ) := by
      calc (4 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (4 : ℕ)) := (logb_two_pow_nat_dec 4).symm
        _ ≤ Real.logb 2 (N : ℝ) :=
            Real.logb_le_logb_of_le (by norm_num) (by positivity) (by norm_num; exact_mod_cast hN)
    have := (le_div_iff₀ (by linarith : 0 < Real.logb 2 (N : ℝ))).mp h3
    linarith
  have hS_hi' : ∀ᶠ N : ℕ in Filter.atTop, (S N : ℝ) ≤ (2 : ℝ) ^ (f N) := by
    filter_upwards [Filter.eventually_ge_atTop 1, hS_hi] with N hN hSN
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    have h1 : (N : ℝ) ^ c = (2 : ℝ) ^ (c * Real.logb 2 (N : ℝ)) := by
      rw [mul_comm, Real.rpow_mul (by norm_num),
        Real.rpow_logb (by norm_num) (by norm_num) hNpos]
    have h2 : c * Real.logb 2 (N : ℝ) ≤ f N := le_max_right 0 _
    exact le_trans hSN (by rw [h1]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) h2)
  exact thm7c_subexponential_space_impossibility u bCell S M_ram f hf_nn hf_sub hb_sub
    hu_dom hu_min hS_lo hS_hi' hb_pos hMram

/-- **Theorem 7(b)(2) (Aggarwal–Vitter external memory, polynomial block space `S(N) ≤ N^c`):**
For any `c ≥ 1`, block bit-width `B_blk(N) * u(N) = N^{o(1)}`, `u(N) / log₂ N → ∞`, and mutable
internal RAM `M_ram(N) ≤ √N`, no deterministic external-memory structure achieves `O(1)` amortized
I/Os. -/
theorem thm7b_external_memory_io_poly_blocks
    (c : ℝ) (hc : 1 ≤ c) (u B_blk S M_ram : ℕ → ℕ)
    (hB_pos : ∀ᶠ N : ℕ in Filter.atTop, 1 ≤ B_blk N)
    (hb_sub : Filter.Tendsto
      (fun N : ℕ => Real.logb 2 (max 2 ((B_blk N * u N : ℕ) : ℝ)) / Real.logb 2 (N : ℝ))
      Filter.atTop (nhds 0))
    (hu_superlog : Filter.Tendsto (fun N : ℕ => (u N : ℝ) / Real.logb 2 (N : ℝ))
      Filter.atTop Filter.atTop)
    (hS_lo : ∀ᶠ N : ℕ in Filter.atTop, 1 ≤ S N)
    (hS_hi : ∀ᶠ N : ℕ in Filter.atTop, (S N : ℝ) ≤ (N : ℝ) ^ c)
    (hMram : ∀ᶠ N : ℕ in Filter.atTop, (M_ram N : ℝ) ≤ Real.sqrt (N : ℝ)) :
    ∀ T : ℕ, 1 ≤ T →
      ∀ᶠ N in Filter.atTop,
        ∀ (D : IOMembershipStructure (u N) (B_blk N * u N) (S N) (M_ram N))
          (M_init : Mem (B_blk N * u N) (S N)) (c_init : Fin (2 ^ M_ram N)),
          ∃ seq : List (Op (u N)),
            IsValidSeq N (u N) seq ∧
            IsDeleteFreeDistinct seq ∧
            N ≤ seq.length ∧ seq.length ≤ 2 * N ∧
            ¬ CorrectlyExecutesIODeltaAMQWithinAmortizedFrom D M_init c_init 0 seq (T : ℝ) := by
  intro T hT
  have hev_u1 : ∀ᶠ N in Filter.atTop, 1 ≤ u N := by
    have hev := Filter.tendsto_atTop.mp hu_superlog 1
    filter_upwards [Filter.eventually_ge_atTop 16, hev] with N hN h1
    have hlogN_ge4 : (4 : ℝ) ≤ Real.logb 2 (N : ℝ) := by
      calc (4 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (4 : ℕ)) := (logb_two_pow_nat_dec 4).symm
        _ ≤ Real.logb 2 (N : ℝ) :=
            Real.logb_le_logb_of_le (by norm_num) (by positivity) (by norm_num; exact_mod_cast hN)
    have := (le_div_iff₀ (by linarith : 0 < Real.logb 2 (N : ℝ))).mp h1
    exact_mod_cast (show (1 : ℝ) ≤ (u N : ℝ) by linarith)
  let bCell' : ℕ → ℕ := fun N => max 1 (B_blk N * u N)
  have hb_sub' : Filter.Tendsto
      (fun N : ℕ => Real.logb 2 (max 2 (bCell' N : ℝ)) / Real.logb 2 (N : ℝ))
      Filter.atTop (nhds 0) := by
    refine hb_sub.congr' ?_
    filter_upwards [hB_pos, hev_u1] with N hBN hu1
    have hge1 : 1 ≤ B_blk N * u N := Nat.mul_pos hBN hu1
    simp [bCell', max_eq_right hge1]
  have hmain := thm7c_unbounded_keys_impossibility c hc u bCell' S M_ram hb_sub' hu_superlog
    hS_lo hS_hi (Filter.Eventually.of_forall fun N => le_max_left 1 _) hMram T hT
  filter_upwards [hmain, hB_pos, hev_u1] with N hN hBN hu1
  have hEq : bCell' N = B_blk N * u N := max_eq_right (Nat.mul_pos hBN hu1)
  rw [hEq] at hN
  exact hN

/-! ## 7. Theorem 7(d): Decoupled & External-Memory `d`-I/O Threshold and `Ω(log N)` Randomness -/

private lemma thm7d_exists_N0
    (c : ℝ) (_hc : 1 ≤ c) (η : ℝ) (hη : 0 < η) (d : ℕ) :
    let α : ℝ := min 1 η
    let E : ℕ := depthExp d
    ∃ N₀ : ℕ, 16 ≤ N₀ ∧
      ∀ N : ℕ, N₀ ≤ N →
        2 * 1000000 * (21 : ℝ) ^ d ≤ (N : ℝ) ^ (α / (8 * (E : ℝ))) ∧
        (24 : ℝ) ≤ (N : ℝ) ^ (α / (4 * (E : ℝ))) ∧
        2 * ((Nat.clog 2 (2 * N ^ (Nat.ceil c + 1) + 1) : ℕ) : ℝ) ≤
          (N : ℝ) ^ (α / (4 * (E : ℝ))) ∧
        (2 : ℝ) ^ (d + 1) ≤ (N : ℝ) ^ ((5 / 8 : ℝ) * α) ∧
        Real.logb 2 (N : ℝ) + 1 + Real.sqrt (N : ℝ) ≤ (N : ℝ) ^ (3 / 4 : ℝ) := by
  dsimp only
  set α : ℝ := min 1 η
  have hα_pos : 0 < α := lt_min zero_lt_one hη
  set E : ℕ := depthExp d
  have hE_ge10 : 10 ≤ E := eMax_ge_ten d 0 1 0 0
  have hE_pos : (0 : ℝ) < (E : ℝ) := by exact_mod_cast (show 0 < E by omega)
  set exp8 : ℝ := α / (8 * (E : ℝ))
  set exp4 : ℝ := α / (4 * (E : ℝ))
  have hexp8_pos : 0 < exp8 := by positivity
  have hexp4_pos : 0 < exp4 := by positivity
  have hpow8_top : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ exp8) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hexp8_pos).comp tendsto_natCast_atTop_atTop
  have hpow4_top : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ exp4) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hexp4_pos).comp tendsto_natCast_atTop_atTop
  have hpow58_top : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ ((5 / 8 : ℝ) * α))
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop
  have hlog_div_rpow : ∀ p : ℝ, 0 < p →
      Filter.Tendsto (fun N : ℕ => Real.logb 2 (N : ℝ) / (N : ℝ) ^ p) Filter.atTop (nhds 0) := by
    intro p hp
    have h1 : Filter.Tendsto (fun x : ℝ => Real.log x / x ^ p) Filter.atTop (nhds 0) := by
      simpa using (isLittleO_log_rpow_atTop hp).tendsto_div_nhds_zero
    have h2 := (h1.comp tendsto_natCast_atTop_atTop).div_const (Real.log 2)
    simpa [Real.logb, div_div, mul_comm ((_ : ℝ) ^ p), zero_div] using h2
  have hev1 : ∀ᶠ N : ℕ in Filter.atTop, 2 * 1000000 * (21 : ℝ) ^ d ≤ (N : ℝ) ^ exp8 :=
    Filter.tendsto_atTop.mp hpow8_top _
  have hev2 : ∀ᶠ N : ℕ in Filter.atTop, (24 : ℝ) ≤ (N : ℝ) ^ exp4 :=
    Filter.tendsto_atTop.mp hpow4_top _
  have hev3 : ∀ᶠ N : ℕ in Filter.atTop,
      2 * ((Nat.clog 2 (2 * N ^ (Nat.ceil c + 1) + 1) : ℕ) : ℝ) ≤ (N : ℝ) ^ exp4 := by
    have hlt := (tendsto_order.mp (hlog_div_rpow exp4 hexp4_pos)).2
      (1 / (4 * ((Nat.ceil c + 2 : ℕ) : ℝ))) (by positivity)
    filter_upwards [Filter.eventually_ge_atTop 16, hlt] with N hN hdiv
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    have hlogN_ge4 : (4 : ℝ) ≤ Real.logb 2 (N : ℝ) := by
      calc (4 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (4 : ℕ)) := (logb_two_pow_nat_dec 4).symm
        _ ≤ Real.logb 2 (N : ℝ) :=
            Real.logb_le_logb_of_le (by norm_num) (by positivity) (by norm_num; exact_mod_cast hN)
    have hN_rpow : (N : ℝ) = (2 : ℝ) ^ (Real.logb 2 (N : ℝ)) :=
      (Real.rpow_logb (by norm_num) (by norm_num) hNpos).symm
    have harg_le : ((2 * N ^ (Nat.ceil c + 1) + 1 : ℕ) : ℝ) ≤
        (2 : ℝ) ^ (((Nat.ceil c + 1 : ℕ) : ℝ) * Real.logb 2 (N : ℝ) + 2) := by
      have h1 : (1 : ℝ) ≤ (N : ℝ) ^ (Nat.ceil c + 1) :=
        one_le_pow₀ (by exact_mod_cast (show 1 ≤ N by omega))
      have h2 : ((2 * N ^ (Nat.ceil c + 1) + 1 : ℕ) : ℝ) ≤ 4 * (N : ℝ) ^ (Nat.ceil c + 1) := by
        push_cast; linarith
      have h3 : 4 * (N : ℝ) ^ (Nat.ceil c + 1) =
          (2 : ℝ) ^ (((Nat.ceil c + 1 : ℕ) : ℝ) * Real.logb 2 (N : ℝ) + 2) := by
        rw [Real.rpow_add (by norm_num), show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num,
          mul_comm (((Nat.ceil c + 1 : ℕ) : ℝ)), Real.rpow_mul (by norm_num), ← hN_rpow,
          Real.rpow_natCast]
        ring
      linarith
    have hclog_le : (Nat.clog 2 (2 * N ^ (Nat.ceil c + 1) + 1) : ℝ) ≤
        ((Nat.ceil c + 1 : ℕ) : ℝ) * Real.logb 2 (N : ℝ) + 3 := by
      have hk : Nat.clog 2 (2 * N ^ (Nat.ceil c + 1) + 1) ≤
          Nat.ceil (((Nat.ceil c + 1 : ℕ) : ℝ) * Real.logb 2 (N : ℝ) + 2) := by
        rw [Nat.clog_le_iff_le_pow (by norm_num)]
        have h1 : ((2 * N ^ (Nat.ceil c + 1) + 1 : ℕ) : ℝ) ≤
            ((2 ^ Nat.ceil (((Nat.ceil c + 1 : ℕ) : ℝ) * Real.logb 2 (N : ℝ) + 2) : ℕ) : ℝ) := by
          rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
          exact le_trans harg_le (Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _))
        exact_mod_cast h1
      have h2 := Nat.ceil_lt_add_one
        (by positivity : 0 ≤ ((Nat.ceil c + 1 : ℕ) : ℝ) * Real.logb 2 (N : ℝ) + 2)
      have h2' : (Nat.ceil (((Nat.ceil c + 1 : ℕ) : ℝ) * Real.logb 2 (N : ℝ) + 2) : ℝ) ≤
          ((Nat.ceil c + 1 : ℕ) : ℝ) * Real.logb 2 (N : ℝ) + 3 := by linarith
      exact le_trans (Nat.cast_le.mpr hk) h2'
    have hmul := (div_lt_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) ^ exp4)).mp hdiv
    have hden_pos : (0 : ℝ) < 4 * ((Nat.ceil c + 2 : ℕ) : ℝ) := by positivity
    have h3 : 4 * ((Nat.ceil c + 2 : ℕ) : ℝ) * Real.logb 2 (N : ℝ) < (N : ℝ) ^ exp4 := by
      have hm := mul_lt_mul_of_pos_left hmul hden_pos
      have heq : 4 * ((Nat.ceil c + 2 : ℕ) : ℝ) * (1 / (4 * ((Nat.ceil c + 2 : ℕ) : ℝ)) * (N : ℝ) ^ exp4) =
          (N : ℝ) ^ exp4 := by field_simp [hden_pos.ne']
      linarith
    have h4 : 2 * (((Nat.ceil c + 1 : ℕ) : ℝ) * Real.logb 2 (N : ℝ) + 3) ≤
        4 * ((Nat.ceil c + 2 : ℕ) : ℝ) * Real.logb 2 (N : ℝ) := by
      push_cast; nlinarith
    linarith
  have hev4 : ∀ᶠ N : ℕ in Filter.atTop, (2 : ℝ) ^ (d + 1) ≤ (N : ℝ) ^ ((5 / 8 : ℝ) * α) :=
    Filter.tendsto_atTop.mp hpow58_top _
  have hev5 : ∀ᶠ N : ℕ in Filter.atTop,
      Real.logb 2 (N : ℝ) + 1 + Real.sqrt (N : ℝ) ≤ (N : ℝ) ^ (3 / 4 : ℝ) := by
    have hlog34 := (tendsto_order.mp (hlog_div_rpow (3 / 4) (by norm_num))).2
      (1 / 4) (by norm_num)
    have hpow14 := Filter.tendsto_atTop.mp
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop) 4
    filter_upwards [Filter.eventually_ge_atTop 16, hlog34, hpow14] with N hN hld hq
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    have h1 := (div_lt_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) ^ (3 / 4 : ℝ))).mp hld
    have h2 : (1 : ℝ) ≤ (1 / 4 : ℝ) * (N : ℝ) ^ (3 / 4 : ℝ) := by
      have : (4 : ℝ) ≤ (N : ℝ) ^ (3 / 4 : ℝ) := le_trans hq
        (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ N by omega)) (by norm_num))
      linarith
    have h3 : Real.sqrt (N : ℝ) ≤ (1 / 4 : ℝ) * (N : ℝ) ^ (3 / 4 : ℝ) := by
      dsimp only [Function.comp_apply] at hq
      rw [Real.sqrt_eq_rpow]
      have heq : (N : ℝ) ^ (3 / 4 : ℝ) = (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_add hNpos]; congr 1; norm_num
      rw [heq]; nlinarith [Real.rpow_pos_of_pos hNpos (1 / 2 : ℝ)]
    linarith
  have hevAll := (((((Filter.eventually_ge_atTop 16).and hev1).and hev2).and hev3).and hev4).and hev5
  rw [Filter.eventually_atTop] at hevAll
  obtain ⟨N₀, hN₀⟩ := hevAll
  refine ⟨max 16 N₀, le_max_left 16 N₀, fun N hN => ?_⟩
  obtain ⟨⟨⟨⟨⟨_, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := hN₀ N (le_trans (le_max_right _ _) hN)
  exact ⟨h1, h2, h3, h4, h5⟩

/-- Core contradiction for Theorem 7(d): given threshold `N₀(c, η, d)` independent of
`u, bCell, M_ram, K`, any `K`-ensemble of `(u, bCell, S, M_ram)` structures succeeding on every
pairwise-distinct insertion sequence of length `≤ N` with `≤ d` I/Os and `≤ ⌊T N⌋` block changes
must satisfy `N ^ (min 1 η / (8 * depthExp d)) < K * T`. -/
private theorem thm7d_core_threshold
    (c : ℝ) (hc : 1 ≤ c) (η : ℝ) (hη : 0 < η) (d : ℕ) (_hd : 1 ≤ d) :
    ∃ N₀ : ℕ, 16 ≤ N₀ ∧
      ∀ (N : ℕ), N₀ ≤ N →
        ∀ (u bCell S M_ram K : ℕ) (δ T : ℝ),
          Nat.ceil (((c - 1) * (d : ℝ) + 1 + η) * Real.logb 2 (N : ℝ)) ≤ u →
          1 ≤ bCell →
          (bCell : ℝ) ≤ (N : ℝ) ^ (min 1 η / (4 * (depthExp d : ℝ))) →
          1 ≤ S →
          (S : ℝ) ≤ (N : ℝ) ^ c →
          (M_ram : ℝ) ≤ Real.sqrt (N : ℝ) →
          0 ≤ δ →
          δ ≤ (N : ℝ) ^ (-(((c - 1) * (d : ℝ) + η))) →
          1 ≤ K →
          1 ≤ T →
          ∀ (D : Fin K → IOMembershipStructure u bCell S M_ram)
            (M_init : Fin K → Mem bCell S) (c_init : Fin K → Fin (2 ^ M_ram)),
            (∀ ks : List (Fin (2 ^ u)), ks.Nodup → ks.length ≤ N →
              ∃ i : Fin K, IsIOGoodOnInserts (D i) (M_init i) (c_init i) d δ
                (Nat.floor (T * (N : ℝ))) ks) →
            (N : ℝ) ^ (min 1 η / (8 * (depthExp d : ℝ))) < (K : ℝ) * T := by
  obtain ⟨N₀, hN₀16, hN₀⟩ := thm7d_exists_N0 c hc η hη d
  refine ⟨N₀, hN₀16, ?_⟩
  intro N hN u bCell S M_ram K δ T hu_ge hb1 hb_hi hS1 hS_hi hMram hδ0 hδ_hi hK hT
    D M_init c_init hGood
  set α : ℝ := min 1 η
  have hα_pos : 0 < α := lt_min zero_lt_one hη
  have hα_le1 : α ≤ 1 := min_le_left 1 η
  have hα_leη : α ≤ η := min_le_right 1 η
  set E : ℕ := depthExp d
  have hE_ge10 : 10 ≤ E := eMax_ge_ten d 0 1 0 0
  have hE_pos : (0 : ℝ) < (E : ℝ) := by exact_mod_cast (show 0 < E by omega)
  set exp8 : ℝ := α / (8 * (E : ℝ))
  set exp4 : ℝ := α / (4 * (E : ℝ))
  have hN16 : 16 ≤ N := le_trans hN₀16 hN
  obtain ⟨hN_exp8, hN_24, hN_clog, hN_58, hN_34⟩ := hN₀ N hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  by_contra hKT_le
  push Not at hKT_le
  set C₀ : ℕ := max 1 (Nat.ceil ((S : ℝ) / (N : ℝ)))
  have hC₀1 : 1 ≤ C₀ := le_max_left 1 _
  have hSC₀ : S ≤ C₀ * N := ceil_div_le_mul (by omega)
  have hC₀_ub : (C₀ : ℝ) ≤ 2 * (N : ℝ) ^ (c - 1) := ceil_div_le_two_rpow (by omega) hc hS_hi
  set T' : ℕ := Nat.ceil ((K : ℝ) * T)
  have hT'1 : 1 ≤ T' := by
    have : (1 : ℝ) ≤ (K : ℝ) * T := by
      have : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
      nlinarith
    have hcl := Nat.le_ceil ((K : ℝ) * T)
    exact_mod_cast le_trans this hcl
  have hT'_le : (T' : ℝ) ≤ 2 * ((K : ℝ) * T) := by
    have h1 : (1 : ℝ) ≤ (K : ℝ) * T := by
      have : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
      nlinarith
    have hlt := Nat.ceil_lt_add_one (by linarith : 0 ≤ (K : ℝ) * T)
    linarith
  have hKB : K * Nat.floor (T * (N : ℝ)) ≤ T' * N := by
    have hr : ((K * Nat.floor (T * (N : ℝ)) : ℕ) : ℝ) ≤ ((T' * N : ℕ) : ℝ) := by
      push_cast
      have hfl := Nat.floor_le (by positivity : 0 ≤ T * (N : ℝ))
      have hcl := Nat.le_ceil ((K : ℝ) * T)
      nlinarith [show (0 : ℝ) ≤ (K : ℝ) by positivity]
    exact_mod_cast hr
  have hK_le_exp8 : (K : ℝ) ≤ (N : ℝ) ^ exp8 := by
    have : (K : ℝ) ≤ (K : ℝ) * T := le_mul_of_one_le_right (by positivity) hT
    linarith
  have hK_le_N : (K : ℝ) ≤ (N : ℝ) := by
    have hexp8_le1 : exp8 ≤ 1 := by
      dsimp [exp8]
      rw [div_le_one (by positivity)]
      have : (1 : ℝ) ≤ (E : ℝ) := by exact_mod_cast (show 1 ≤ E by omega)
      linarith
    calc (K : ℝ) ≤ (N : ℝ) ^ exp8 := hK_le_exp8
      _ ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 hexp8_le1
      _ = (N : ℝ) := Real.rpow_one _
  set W_cat : ℕ := effWidth bCell ((K * C₀) * N)
  have hKC₀N_le : (K * C₀) * N + 1 ≤ 2 * N ^ (Nat.ceil c + 1) + 1 := by
    have hr : (((K * C₀) * N : ℕ) : ℝ) ≤ ((2 * N ^ (Nat.ceil c + 1) : ℕ) : ℝ) := by
      push_cast
      have h1 : (K : ℝ) * (C₀ : ℝ) * (N : ℝ) ≤ (N : ℝ) * (2 * (N : ℝ) ^ (c - 1)) * (N : ℝ) := by
        have hm := mul_le_mul hK_le_N hC₀_ub (by positivity) (by positivity)
        nlinarith
      have h2 : (N : ℝ) * (2 * (N : ℝ) ^ (c - 1)) * (N : ℝ) = 2 * (N : ℝ) ^ (c + 1) := by
        have heq : (N : ℝ) * (N : ℝ) ^ (c - 1) * (N : ℝ) = (N : ℝ) ^ (c + 1) := by
          calc (N : ℝ) * (N : ℝ) ^ (c - 1) * (N : ℝ)
              = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (c - 1) * (N : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
            _ = (N : ℝ) ^ (c + 1) := by
                rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos]; congr 1; ring
        linarith
      have h3 : (N : ℝ) ^ (c + 1) ≤ (N : ℝ) ^ ((Nat.ceil c + 1 : ℕ) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hN1 (by push_cast; linarith [Nat.le_ceil c])
      rw [Real.rpow_natCast] at h3
      linarith
    have hnat : (K * C₀) * N ≤ 2 * N ^ (Nat.ceil c + 1) := by exact_mod_cast hr
    omega
  have hW_cat_le : (W_cat : ℝ) ≤ (N : ℝ) ^ exp4 := by
    have hclog_mono : Nat.clog 2 ((K * C₀) * N + 1) ≤ Nat.clog 2 (2 * N ^ (Nat.ceil c + 1) + 1) :=
      Nat.clog_mono_right 2 hKC₀N_le
    have hW_def : (W_cat : ℝ) =
        max (24 : ℝ) (max (bCell : ℝ) (2 * (Nat.clog 2 ((K * C₀) * N + 1) : ℝ))) := by
      dsimp [W_cat, effWidth]; push_cast; rfl
    rw [hW_def]
    refine max_le hN_24 (max_le hb_hi ?_)
    have hcm : (Nat.clog 2 ((K * C₀) * N + 1) : ℝ) ≤ (Nat.clog 2 (2 * N ^ (Nat.ceil c + 1) + 1) : ℝ) := by
      exact_mod_cast hclog_mono
    linarith
  let β₁ : ℕ := 1000000 * 21 ^ d * T'
  let β : ℕ := max β₁ W_cat
  have hβ1 : 1000000 ≤ β := by
    have h1 : 1 ≤ 21 ^ d := Nat.one_le_pow d 21 (by norm_num)
    have h2 : 1000000 ≤ β₁ := by
      calc 1000000 = 1000000 * 1 * 1 := by ring
        _ ≤ 1000000 * 21 ^ d * T' := Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) hT'1
    exact le_trans h2 (le_max_left _ _)
  have hβ_le_exp4 : (β : ℝ) ≤ (N : ℝ) ^ exp4 := by
    have hβ₁_le : (β₁ : ℝ) ≤ (N : ℝ) ^ exp4 := by
      have hsq : (N : ℝ) ^ exp8 * (N : ℝ) ^ exp8 = (N : ℝ) ^ exp4 := by
        rw [← Real.rpow_add hNpos]; congr 1; dsimp [exp8, exp4]; ring
      have hprod : (β₁ : ℝ) ≤ (2 * 1000000 * (21 : ℝ) ^ d) * ((K : ℝ) * T) := by
        have h21nn : (0 : ℝ) ≤ 1000000 * (21 : ℝ) ^ d := by positivity
        calc (β₁ : ℝ) = (1000000 * (21 : ℝ) ^ d) * (T' : ℝ) := by dsimp [β₁]; push_cast; ring
          _ ≤ (1000000 * (21 : ℝ) ^ d) * (2 * ((K : ℝ) * T)) := mul_le_mul_of_nonneg_left hT'_le h21nn
          _ = (2 * 1000000 * (21 : ℝ) ^ d) * ((K : ℝ) * T) := by ring
      have hm := mul_le_mul hN_exp8 hKT_le (by positivity) (by positivity)
      linarith
    have hβ_def : (β : ℝ) = max (β₁ : ℝ) (W_cat : ℝ) := by dsimp [β]; push_cast; rfl
    rw [hβ_def]
    exact max_le hβ₁_le hW_cat_le
  have hβE_le_α4 : (β : ℝ) ^ E ≤ (N : ℝ) ^ (α / 4) := by
    calc (β : ℝ) ^ E
        ≤ ((N : ℝ) ^ exp4) ^ E := pow_le_pow_left₀ (by positivity) hβ_le_exp4 E
      _ = (N : ℝ) ^ (exp4 * (E : ℝ)) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
      _ = (N : ℝ) ^ (α / 4) := by congr 1; dsimp [exp4]; field_simp [hE_pos.ne']
  have hβE_le_N14 : (β : ℝ) ^ E ≤ (N : ℝ) ^ (1 / 4 : ℝ) :=
    le_trans hβE_le_α4 (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith))
  have hβN : β ^ E ≤ N := by
    have hr : ((β ^ E : ℕ) : ℝ) ≤ (N : ℝ) := by
      push_cast
      calc (β : ℝ) ^ E ≤ (N : ℝ) ^ (1 / 4 : ℝ) := hβE_le_N14
        _ ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
        _ = (N : ℝ) := Real.rpow_one _
    exact_mod_cast hr
  have hB_cat : ((Nat.clog 2 K + M_ram : ℕ) : ℝ) ≤ (N : ℝ) / (β : ℝ) ^ dParam d 0 1 := by
    have hclogK : (Nat.clog 2 K : ℝ) ≤ Real.logb 2 (N : ℝ) + 1 := by
      have hk : Nat.clog 2 K ≤ Nat.ceil (Real.logb 2 (N : ℝ)) := by
        rw [Nat.clog_le_iff_le_pow (by norm_num)]
        have h1 : (K : ℝ) ≤ ((2 ^ Nat.ceil (Real.logb 2 (N : ℝ)) : ℕ) : ℝ) := by
          push_cast; rw [← Real.rpow_natCast]
          calc (K : ℝ) ≤ (N : ℝ) := hK_le_N
            _ = (2 : ℝ) ^ (Real.logb 2 (N : ℝ)) :=
                (Real.rpow_logb (by norm_num) (by norm_num) hNpos).symm
            _ ≤ (2 : ℝ) ^ (Nat.ceil (Real.logb 2 (N : ℝ)) : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
        exact_mod_cast h1
      have h2 := Nat.ceil_lt_add_one (Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) hN1)
      exact le_trans (by exact_mod_cast hk) h2.le
    have hN34_eq : (N : ℝ) ^ (3 / 4 : ℝ) = (N : ℝ) / (N : ℝ) ^ (1 / 4 : ℝ) := by
      rw [eq_div_iff (by positivity : (N : ℝ) ^ (1 / 4 : ℝ) ≠ 0), ← Real.rpow_add hNpos]
      norm_num
    have hβ1R : (1 : ℝ) ≤ (β : ℝ) := by
      exact_mod_cast (le_trans (by norm_num : 1 ≤ 1000000) hβ1)
    have hdE : dParam d 0 1 ≤ E := dParam_le_eMax d 0 1 0 0
    have hd_le : (β : ℝ) ^ dParam d 0 1 ≤ (β : ℝ) ^ E := pow_le_pow_right₀ hβ1R hdE
    push_cast
    calc (Nat.clog 2 K : ℝ) + (M_ram : ℝ)
        ≤ Real.logb 2 (N : ℝ) + 1 + Real.sqrt (N : ℝ) := by linarith
      _ ≤ (N : ℝ) ^ (3 / 4 : ℝ) := hN_34
      _ = (N : ℝ) / (N : ℝ) ^ (1 / 4 : ℝ) := hN34_eq
      _ ≤ (N : ℝ) / (β : ℝ) ^ E :=
          div_le_div_of_nonneg_left hNpos.le (by positivity) hβE_le_N14
      _ ≤ (N : ℝ) / (β : ℝ) ^ dParam d 0 1 :=
          div_le_div_of_nonneg_left hNpos.le (by positivity) hd_le
  have hK_pow_d : (K : ℝ) ^ d ≤ (N : ℝ) ^ (α / 8) := by
    have hd_le_E : (d : ℝ) ≤ (E : ℝ) := by exact_mod_cast d_le_depthExp_dec d
    have hexp_le : exp8 * (d : ℝ) ≤ α / 8 := by
      dsimp [exp8]
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      calc α * (d : ℝ) * 8 = 8 * α * (d : ℝ) := by ring
        _ ≤ 8 * α * (E : ℝ) := mul_le_mul_of_nonneg_left hd_le_E (by linarith)
        _ = α * (8 * (E : ℝ)) := by ring
    calc (K : ℝ) ^ d
        ≤ ((N : ℝ) ^ exp8) ^ d := pow_le_pow_left₀ (by positivity) hK_le_exp8 d
      _ = (N : ℝ) ^ (exp8 * (d : ℝ)) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
      _ ≤ (N : ℝ) ^ (α / 8) := Real.rpow_le_rpow_of_exponent_le hN1 hexp_le
  have hC₀_pow_d : (C₀ : ℝ) ^ d ≤ (2 : ℝ) ^ d * (N : ℝ) ^ ((c - 1) * (d : ℝ)) := by
    calc (C₀ : ℝ) ^ d
        ≤ (2 * (N : ℝ) ^ (c - 1)) ^ d := pow_le_pow_left₀ (by positivity) hC₀_ub d
      _ = (2 : ℝ) ^ d * ((N : ℝ) ^ (c - 1)) ^ d := mul_pow _ _ _
      _ = (2 : ℝ) ^ d * (N : ℝ) ^ ((c - 1) * (d : ℝ)) := by
          rw [← Real.rpow_natCast ((N : ℝ) ^ (c - 1)), ← Real.rpow_mul hNpos.le]
  have h2u_ge : (N : ℝ) ^ ((c - 1) * (d : ℝ) + 1 + η) ≤ (2 : ℝ) ^ u := by
    have h1 : (N : ℝ) ^ ((c - 1) * (d : ℝ) + 1 + η) =
        (2 : ℝ) ^ (((c - 1) * (d : ℝ) + 1 + η) * Real.logb 2 (N : ℝ)) := by
      rw [mul_comm (((c - 1) * (d : ℝ) + 1 + η)), Real.rpow_mul (by norm_num),
        Real.rpow_logb (by norm_num) (by norm_num) hNpos]
    have huR : ((c - 1) * (d : ℝ) + 1 + η) * Real.logb 2 (N : ℝ) ≤ (u : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast hu_ge)
    rw [h1, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) huR
  have hΛN_le : (N : ℝ) * (1 + δ * (2 : ℝ) ^ u / (N : ℝ)) ≤
      2 * (N : ℝ) ^ (-(((c - 1) * (d : ℝ) + η))) * (2 : ℝ) ^ u := by
    have heq : (N : ℝ) * (1 + δ * (2 : ℝ) ^ u / (N : ℝ)) = (N : ℝ) + δ * (2 : ℝ) ^ u := by
      field_simp [hNpos.ne']
    rw [heq]
    have hN_le : (N : ℝ) ≤ (N : ℝ) ^ (-(((c - 1) * (d : ℝ) + η))) * (2 : ℝ) ^ u := by
      have hmul : (N : ℝ) ^ (-(((c - 1) * (d : ℝ) + η))) *
          (N : ℝ) ^ ((c - 1) * (d : ℝ) + 1 + η) = (N : ℝ) := by
        rw [← Real.rpow_add hNpos]
        have : -((c - 1) * (d : ℝ) + η) + ((c - 1) * (d : ℝ) + 1 + η) = 1 := by ring
        rw [this, Real.rpow_one]
      calc (N : ℝ) = (N : ℝ) ^ (-(((c - 1) * (d : ℝ) + η))) *
            (N : ℝ) ^ ((c - 1) * (d : ℝ) + 1 + η) := hmul.symm
        _ ≤ (N : ℝ) ^ (-(((c - 1) * (d : ℝ) + η))) * (2 : ℝ) ^ u :=
            mul_le_mul_of_nonneg_left h2u_ge (by positivity)
    have hδ_term : δ * (2 : ℝ) ^ u ≤ (N : ℝ) ^ (-(((c - 1) * (d : ℝ) + η))) * (2 : ℝ) ^ u :=
      mul_le_mul_of_nonneg_right hδ_hi (by positivity)
    linarith
  have hβU : (N : ℝ) * ((K * C₀ : ℕ) : ℝ) ^ d * (1 + δ * (2 : ℝ) ^ u / (N : ℝ)) *
      (β : ℝ) ^ E ≤ (2 : ℝ) ^ u := by
    have hKC : ((K * C₀ : ℕ) : ℝ) ^ d = (K : ℝ) ^ d * (C₀ : ℝ) ^ d := by
      push_cast; exact mul_pow _ _ _
    rw [hKC]
    have hr : (N : ℝ) * ((K : ℝ) ^ d * (C₀ : ℝ) ^ d) * (1 + δ * (2 : ℝ) ^ u / (N : ℝ)) *
        (β : ℝ) ^ E =
        ((K : ℝ) ^ d * (C₀ : ℝ) ^ d * (β : ℝ) ^ E) *
          ((N : ℝ) * (1 + δ * (2 : ℝ) ^ u / (N : ℝ))) := by ring
    rw [hr]
    have hA : (K : ℝ) ^ d * (C₀ : ℝ) ^ d * (β : ℝ) ^ E ≤
        (2 : ℝ) ^ d * (N : ℝ) ^ ((c - 1) * (d : ℝ) + (3 / 8 : ℝ) * α) := by
      have h1 := mul_le_mul hK_pow_d hC₀_pow_d (by positivity) (by positivity)
      have h2 := mul_le_mul h1 hβE_le_α4 (by positivity) (by positivity)
      have heq : (N : ℝ) ^ (α / 8) * ((2 : ℝ) ^ d * (N : ℝ) ^ ((c - 1) * (d : ℝ))) *
          (N : ℝ) ^ (α / 4) =
          (2 : ℝ) ^ d * (N : ℝ) ^ ((c - 1) * (d : ℝ) + (3 / 8 : ℝ) * α) := by
        have : (N : ℝ) ^ (α / 8) * (N : ℝ) ^ ((c - 1) * (d : ℝ)) * (N : ℝ) ^ (α / 4) =
            (N : ℝ) ^ ((c - 1) * (d : ℝ) + (3 / 8 : ℝ) * α) := by
          rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos]; congr 1; ring
        rw [← this]; ring
      linarith
    have hB := mul_le_mul hA hΛN_le (by positivity) (by positivity)
    have hcomb :
        (2 : ℝ) ^ d * (N : ℝ) ^ ((c - 1) * (d : ℝ) + (3 / 8 : ℝ) * α) *
          (2 * (N : ℝ) ^ (-(((c - 1) * (d : ℝ) + η))) * (2 : ℝ) ^ u) =
        ((2 : ℝ) ^ (d + 1) * (N : ℝ) ^ ((3 / 8 : ℝ) * α - η)) * (2 : ℝ) ^ u := by
      have h2p : (2 : ℝ) ^ d * 2 = (2 : ℝ) ^ (d + 1) := by rw [pow_succ]
      have hNp : (N : ℝ) ^ ((c - 1) * (d : ℝ) + (3 / 8 : ℝ) * α) *
          (N : ℝ) ^ (-(((c - 1) * (d : ℝ) + η))) = (N : ℝ) ^ ((3 / 8 : ℝ) * α - η) := by
        rw [← Real.rpow_add hNpos]; congr 1; ring
      calc (2 : ℝ) ^ d * (N : ℝ) ^ ((c - 1) * (d : ℝ) + (3 / 8 : ℝ) * α) *
            (2 * (N : ℝ) ^ (-(((c - 1) * (d : ℝ) + η))) * (2 : ℝ) ^ u)
          = ((2 : ℝ) ^ d * 2) *
            ((N : ℝ) ^ ((c - 1) * (d : ℝ) + (3 / 8 : ℝ) * α) *
              (N : ℝ) ^ (-(((c - 1) * (d : ℝ) + η)))) * (2 : ℝ) ^ u := by ring
        _ = ((2 : ℝ) ^ (d + 1) * (N : ℝ) ^ ((3 / 8 : ℝ) * α - η)) * (2 : ℝ) ^ u := by rw [h2p, hNp]
    have hfac_le1 : (2 : ℝ) ^ (d + 1) * (N : ℝ) ^ ((3 / 8 : ℝ) * α - η) ≤ 1 := by
      have hpow_le : (N : ℝ) ^ ((3 / 8 : ℝ) * α - η) ≤ (N : ℝ) ^ (-((5 / 8 : ℝ) * α)) :=
        Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
      calc (2 : ℝ) ^ (d + 1) * (N : ℝ) ^ ((3 / 8 : ℝ) * α - η)
          ≤ (2 : ℝ) ^ (d + 1) * (N : ℝ) ^ (-((5 / 8 : ℝ) * α)) :=
            mul_le_mul_of_nonneg_left hpow_le (by positivity)
        _ ≤ 1 := by
            rw [Real.rpow_neg hNpos.le, mul_inv_le_iff₀ (by positivity), one_mul]
            exact hN_58
    have hfin : ((2 : ℝ) ^ (d + 1) * (N : ℝ) ^ ((3 / 8 : ℝ) * α - η)) * (2 : ℝ) ^ u ≤ (2 : ℝ) ^ u := by
      simpa [one_mul] using mul_le_mul_of_nonneg_right hfac_le1 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ u)
    linarith
  obtain ⟨ks, hnd, hlen, hno⟩ :=
    dec_ensemble_io_cell_changes N u bCell W_cat K C₀ d T' (Nat.floor (T * (N : ℝ))) β M_ram δ
      hN16 hK hC₀1 hT'1 hδ0 hβ1 (twentyfour_le_effWidth _ _) (bCell_le_effWidth _ _)
      (two_mul_clog_le_effWidth _ _) (le_max_right _ _) (le_max_left _ _) hKB hB_cat hβN hβU
      (fun i => embedIOStructure hSC₀ (D i))
      (fun i => padIOMem hSC₀ (M_init i))
      c_init
  obtain ⟨i, hi⟩ := hGood ks hnd hlen
  exact hno i ((isIOGoodOnInserts_embedIOStructure hSC₀ (D i) (M_init i) (c_init i)
    d δ (Nat.floor (T * (N : ℝ))) ks).mpr hi)

/-- **Theorem 7(d) (Decoupled & External-Memory `Ω(log N)` Shannon-Entropy Lower Bound):**
Threshold `N₀(c, η, d)` is completely independent of `u, bCell, M_ram, Ω, μ`, with **no upper
cutoff on `u`**, covering arbitrary external-memory block widths `bCell = B_blk * u` up to
`N^{min(1, η)/(4 E(d))}` and free mutable internal RAM `M_ram ≤ √N`. -/
theorem thm7d_decoupled_io_shannon_entropy
    (c : ℝ) (hc : 1 ≤ c) (η : ℝ) (hη : 0 < η) (d : ℕ) (hd : 1 ≤ d) :
    ∃ N₀ : ℕ, 16 ≤ N₀ ∧
      ∀ (N : ℕ), N₀ ≤ N →
        ∀ (u bCell S M_ram : ℕ) (δ T γ : ℝ),
          Nat.ceil (((c - 1) * (d : ℝ) + 1 + η) * Real.logb 2 (N : ℝ)) ≤ u →
          1 ≤ bCell →
          (bCell : ℝ) ≤ (N : ℝ) ^ (min 1 η / (4 * (depthExp d : ℝ))) →
          1 ≤ S →
          (S : ℝ) ≤ (N : ℝ) ^ c →
          (M_ram : ℝ) ≤ Real.sqrt (N : ℝ) →
          0 ≤ δ →
          δ ≤ (N : ℝ) ^ (-(((c - 1) * (d : ℝ) + η))) →
          1 ≤ T →
          0 ≤ γ →
          γ < 1 →
          ∀ {Ω : Type*} [Fintype Ω] [Nonempty Ω] (μ : Ω → ℝ),
            IsProbDist μ →
            ∀ (D : Ω → IOMembershipStructure u bCell S M_ram)
              (M_init : Ω → Mem bCell S) (c_init : Ω → Fin (2 ^ M_ram)),
              (∀ ks : List (Fin (2 ^ u)), ks.Nodup → ks.length ≤ N →
                1 - γ ≤ ∑ ω ∈ Finset.univ.filter (fun ω =>
                  IsIOGoodOnInserts (D ω) (M_init ω) (c_init ω) d δ
                    (Nat.floor (T * (N : ℝ))) ks), μ ω) →
              min 1 η / (8 * (depthExp d : ℝ)) * Real.logb 2 (N : ℝ) <
                shannonEntropy μ / (1 - γ) + Real.logb 2 T := by
  obtain ⟨N₀, hN₀16, hCore⟩ := thm7d_core_threshold c hc η hη d hd
  refine ⟨N₀, hN₀16, ?_⟩
  intro N hN u bCell S M_ram δ T γ hu hb1 hb_hi hS1 hS_hi hMram hδ0 hδ_hi hT hγ0 hγ1
    Ω _ _ μ hμ D M_init c_init hGood
  obtain ⟨hmass, hK1, hK_le⟩ := exists_heavy_subset_of_entropy hμ hγ0 hγ1
  set τ : ℝ := shannonEntropy μ / (1 - γ)
  set S_τ : Finset Ω := Finset.univ.filter fun ω => (2 : ℝ) ^ (-τ) ≤ μ ω
  let eqv : Fin S_τ.card ≃ S_τ := S_τ.equivFin.symm
  have hGood_ens : ∀ ks : List (Fin (2 ^ u)), ks.Nodup → ks.length ≤ N →
      ∃ i : Fin S_τ.card,
        IsIOGoodOnInserts (D (eqv i).1) (M_init (eqv i).1) (c_init (eqv i).1) d δ
          (Nat.floor (T * (N : ℝ))) ks := by
    intro ks hnd hlen
    have hfail : ∑ ω ∈ Finset.univ.filter (fun ω =>
        ¬ IsIOGoodOnInserts (D ω) (M_init ω) (c_init ω) d δ (Nat.floor (T * (N : ℝ))) ks), μ ω ≤ γ := by
      have hpart := Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun ω => IsIOGoodOnInserts (D ω) (M_init ω) (c_init ω) d δ (Nat.floor (T * (N : ℝ))) ks) μ
      rw [hμ.2] at hpart
      linarith [hGood ks hnd hlen]
    by_contra hnone
    push Not at hnone
    have hsub : S_τ ⊆ Finset.univ.filter (fun ω =>
        ¬ IsIOGoodOnInserts (D ω) (M_init ω) (c_init ω) d δ (Nat.floor (T * (N : ℝ))) ks) := by
      intro ω hω
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hmem := hnone (eqv.symm ⟨ω, hω⟩)
      simpa using hmem
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun ω _ _ => hμ.1 ω)
    linarith
  have hKT_gt := hCore N hN u bCell S M_ram S_τ.card δ T hu hb1 hb_hi hS1 hS_hi hMram
    hδ0 hδ_hi hK1 hT (fun i => D (eqv i).1) (fun i => M_init (eqv i).1)
    (fun i => c_init (eqv i).1) hGood_ens
  have hNpos : (0 : ℝ) < (N : ℝ) := by have : 16 ≤ N := le_trans hN₀16 hN; positivity
  have hTpos : 0 < T := by linarith
  have hlt : (N : ℝ) ^ (min 1 η / (8 * (depthExp d : ℝ))) < (2 : ℝ) ^ τ * T :=
    lt_of_lt_of_le hKT_gt (mul_le_mul_of_nonneg_right hK_le hTpos.le)
  have hlog := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity) hlt
  rw [Real.logb_rpow_eq_mul_logb_of_pos hNpos,
    Real.logb_mul (by positivity) hTpos.ne',
    Real.logb_rpow (by norm_num) (by norm_num)] at hlog
  exact hlog

/-- **Theorem 7(d) (Uniform `R` Random Bits with Arbitrary Failure Probability `γ ∈ [0, 1)`):**
Gives `R + log₂ T > (min(1, η) / (8 E(d))) * log₂ N` directly without the `1 / (1 - γ)` factor. -/
theorem thm7d_decoupled_io_uniform_bits
    (c : ℝ) (hc : 1 ≤ c) (η : ℝ) (hη : 0 < η) (d : ℕ) (hd : 1 ≤ d) :
    ∃ N₀ : ℕ, 16 ≤ N₀ ∧
      ∀ (N : ℕ), N₀ ≤ N →
        ∀ (u bCell S M_ram R : ℕ) (δ T γ : ℝ),
          Nat.ceil (((c - 1) * (d : ℝ) + 1 + η) * Real.logb 2 (N : ℝ)) ≤ u →
          1 ≤ bCell →
          (bCell : ℝ) ≤ (N : ℝ) ^ (min 1 η / (4 * (depthExp d : ℝ))) →
          1 ≤ S →
          (S : ℝ) ≤ (N : ℝ) ^ c →
          (M_ram : ℝ) ≤ Real.sqrt (N : ℝ) →
          0 ≤ δ →
          δ ≤ (N : ℝ) ^ (-(((c - 1) * (d : ℝ) + η))) →
          1 ≤ T →
          0 ≤ γ →
          γ < 1 →
          ∀ (D : Fin (2 ^ R) → IOMembershipStructure u bCell S M_ram)
            (M_init : Fin (2 ^ R) → Mem bCell S) (c_init : Fin (2 ^ R) → Fin (2 ^ M_ram)),
            (∀ ks : List (Fin (2 ^ u)), ks.Nodup → ks.length ≤ N →
              (1 - γ) * ((2 ^ R : ℕ) : ℝ) ≤
                ((Finset.univ.filter (fun r : Fin (2 ^ R) =>
                  IsIOGoodOnInserts (D r) (M_init r) (c_init r) d δ
                    (Nat.floor (T * (N : ℝ))) ks)).card : ℝ)) →
            min 1 η / (8 * (depthExp d : ℝ)) * Real.logb 2 (N : ℝ) <
              (R : ℝ) + Real.logb 2 T := by
  obtain ⟨N₀, hN₀16, hCore⟩ := thm7d_core_threshold c hc η hη d hd
  refine ⟨N₀, hN₀16, ?_⟩
  intro N hN u bCell S M_ram R δ T γ hu hb1 hb_hi hS1 hS_hi hMram hδ0 hδ_hi hT hγ0 hγ1
    D M_init c_init hGood
  set K : ℕ := Nat.floor (γ * ((2 ^ R : ℕ) : ℝ)) + 1
  have hK1 : 1 ≤ K := Nat.succ_le_succ (Nat.zero_le _)
  have hK_le : K ≤ 2 ^ R := by
    have hlt : γ * ((2 ^ R : ℕ) : ℝ) < ((2 ^ R : ℕ) : ℝ) := by
      have : (0 : ℝ) < ((2 ^ R : ℕ) : ℝ) := by positivity
      nlinarith
    have hfl : Nat.floor (γ * ((2 ^ R : ℕ) : ℝ)) < 2 ^ R :=
      (Nat.floor_lt (by positivity)).mpr hlt
    omega
  have hGood_ens : ∀ ks : List (Fin (2 ^ u)), ks.Nodup → ks.length ≤ N →
      ∃ i : Fin K,
        IsIOGoodOnInserts (D (Fin.castLE hK_le i)) (M_init (Fin.castLE hK_le i))
          (c_init (Fin.castLE hK_le i)) d δ (Nat.floor (T * (N : ℝ))) ks := by
    intro ks hnd hlen
    by_contra hnone
    push Not at hnone
    let badSet : Finset (Fin (2 ^ R)) := Finset.univ.filter fun r =>
      ¬ IsIOGoodOnInserts (D r) (M_init r) (c_init r) d δ (Nat.floor (T * (N : ℝ))) ks
    let goodSet : Finset (Fin (2 ^ R)) := Finset.univ.filter fun r =>
      IsIOGoodOnInserts (D r) (M_init r) (c_init r) d δ (Nat.floor (T * (N : ℝ))) ks
    have hK_sub : Finset.univ.image (Fin.castLE hK_le) ⊆ badSet := by
      intro r hr
      rcases Finset.mem_image.mp hr with ⟨i, _, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnone i⟩
    have hbad_ge : K ≤ badSet.card := by
      have hinj : Function.Injective (Fin.castLE hK_le) := fun a b h =>
        Fin.ext (by simpa using congrArg Fin.val h)
      have hcard_img : (Finset.univ.image (Fin.castLE hK_le)).card = K := by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
      rw [← hcard_img]
      exact Finset.card_le_card hK_sub
    have hpart : goodSet.card + badSet.card = 2 ^ R := by
      have := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin (2 ^ R)))
        (fun r => IsIOGoodOnInserts (D r) (M_init r) (c_init r) d δ
          (Nat.floor (T * (N : ℝ))) ks) (fun _ => (1 : ℕ))
      simpa [goodSet, badSet] using this
    have hK_gt : γ * ((2 ^ R : ℕ) : ℝ) < (K : ℝ) := by
      dsimp [K]; push_cast; exact Nat.lt_floor_add_one _
    have hbad_geR : (K : ℝ) ≤ (badSet.card : ℝ) := by exact_mod_cast hbad_ge
    have hpartR : (goodSet.card : ℝ) + (badSet.card : ℝ) = ((2 ^ R : ℕ) : ℝ) := by
      exact_mod_cast hpart
    linarith [hGood ks hnd hlen]
  have hKT_gt := hCore N hN u bCell S M_ram K δ T hu hb1 hb_hi hS1 hS_hi hMram
    hδ0 hδ_hi hK1 hT (fun i => D (Fin.castLE hK_le i)) (fun i => M_init (Fin.castLE hK_le i))
    (fun i => c_init (Fin.castLE hK_le i)) hGood_ens
  have hNpos : (0 : ℝ) < (N : ℝ) := by have : 16 ≤ N := le_trans hN₀16 hN; positivity
  have hTpos : 0 < T := by linarith
  have hlt : (N : ℝ) ^ (min 1 η / (8 * (depthExp d : ℝ))) < (2 : ℝ) ^ R * T :=
    lt_of_lt_of_le hKT_gt (mul_le_mul_of_nonneg_right (by exact_mod_cast hK_le) hTpos.le)
  have hlog := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity) hlt
  rw [Real.logb_rpow_eq_mul_logb_of_pos hNpos,
    Real.logb_mul (by positivity) hTpos.ne',
    logb_two_pow_nat_dec R] at hlog
  exact hlog

/-- **Theorem 7(d) (Sharp Deterministic `d`-I/O External-Memory / Decoupled Threshold):**
Taking `K = 1` (zero randomness, zero failure probability) gives `T > N^{min(1, η) / (8 E(d))}`
for all `u ≥ ⌈((c - 1) d + 1 + η) log₂ N⌉` (**no upper cutoff on `u`**),
`bCell ≤ N^{min(1, η) / (4 E(d))}`, `S ≤ N^c`, `M_ram ≤ √N`, and `δ ≤ N^{-((c - 1) d + η)}`. -/
theorem thm7d_decoupled_io_deterministic_sharp
    (c : ℝ) (hc : 1 ≤ c) (η : ℝ) (hη : 0 < η) (d : ℕ) (hd : 1 ≤ d) :
    ∃ N₀ : ℕ, 16 ≤ N₀ ∧
      ∀ (N : ℕ), N₀ ≤ N →
        ∀ (u bCell S M_ram : ℕ) (δ T : ℝ),
          Nat.ceil (((c - 1) * (d : ℝ) + 1 + η) * Real.logb 2 (N : ℝ)) ≤ u →
          1 ≤ bCell →
          (bCell : ℝ) ≤ (N : ℝ) ^ (min 1 η / (4 * (depthExp d : ℝ))) →
          1 ≤ S →
          (S : ℝ) ≤ (N : ℝ) ^ c →
          (M_ram : ℝ) ≤ Real.sqrt (N : ℝ) →
          0 ≤ δ →
          δ ≤ (N : ℝ) ^ (-(((c - 1) * (d : ℝ) + η))) →
          1 ≤ T →
          ∀ (D : IOMembershipStructure u bCell S M_ram)
            (M_init : Mem bCell S) (c_init : Fin (2 ^ M_ram)),
            (∀ ks : List (Fin (2 ^ u)), ks.Nodup → ks.length ≤ N →
              IsIOGoodOnInserts D M_init c_init d δ (Nat.floor (T * (N : ℝ))) ks) →
            (N : ℝ) ^ (min 1 η / (8 * (depthExp d : ℝ))) < T := by
  obtain ⟨N₀, hN₀16, hCore⟩ := thm7d_core_threshold c hc η hη d hd
  refine ⟨N₀, hN₀16, ?_⟩
  intro N hN u bCell S M_ram δ T hu hb1 hb_hi hS1 hS_hi hMram hδ0 hδ_hi hT D M_init c_init hGood
  have h := hCore N hN u bCell S M_ram 1 δ T hu hb1 hb_hi hS1 hS_hi hMram hδ0 hδ_hi le_rfl hT
    (fun _ => D) (fun _ => M_init) (fun _ => c_init)
    (fun ks hnd hlen => ⟨⟨0, Nat.zero_lt_one⟩, hGood ks hnd hlen⟩)
  simpa using h

end CellProbeMembership.Decoupled
