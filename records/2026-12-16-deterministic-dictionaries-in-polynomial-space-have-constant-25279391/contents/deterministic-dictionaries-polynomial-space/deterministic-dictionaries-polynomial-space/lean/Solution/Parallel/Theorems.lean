import Solution.Parallel.InductiveBound
import Solution.Decoupled.Theorems

/-!
# Bounded-Round Parallel and 1-Round-Adaptive Dynamic Lower Bounds (Proposition 10.1(2)–(3) & Theorem 9(a)–(c))

Formalizes Section 10 (Proposition 10.1(2)–(3) and Theorem 9(a)–(c)) of `PROOF.md` on top of
the parallel Delta-Replay inductive engine (`Solution.Parallel.InductiveBound`) and Lemma 7.1
(`exists_heavy_subset_of_entropy` in `Solution.RealisticRandomness`):

1. **Ensemble concatenation & Proposition 10.1(2):** `capParROTree`, `shiftParROTree`,
   `mkParEnsembleCacheStruct`, `par_ensemble_io_cell_changes`, and `par_worst_case_io_lower_bound`.
2. **Proposition 10.1(3) — Single-structure and `K`-bank `CleanKill` amortized drivers:**
   `par_symmetric_amortized_lower_bound`, `par_symmetric_amortized_lower_bound_rounds`,
   `par_symmetric_amortized_lower_bound_oneAdaptive`, and
   `par_cleankill_ensemble_amortized_lower_bound`.
3. **Theorem 9(a):** `thm9a_k_round_parallel_amortized_lower_bound` and
   `thm9a_one_round_parallel_amortized_lower_bound` — exponential improvement from
   `Ω(log log log N)` to `Ω((log log N / log log log N)^{1/k})` (and `Ω(log log N / log log log N)`
   for `k = 1` with `M_ram ≤ √N`).
4. **Theorem 9(b):** `thm9b_one_round_adaptive_amortized_lower_bound` — `Ω(log log N / log log log N)`
   amortized lower bound for true 1-round-adaptive (`[1, *]`) structures even with `M_ram = 0`.
5. **Theorem 9(c):** `thm9c_worst_case_shannon_entropy`, `thm9c_worst_case_deterministic_sharp`,
   and `thm9c_randomized_amortized_cleankill_tradeoff`.
-/

namespace CellProbeMembership.Parallel

open CellProbeMembership.Internal
open CellProbeMembership.Decoupled
open scoped Classical

/-! ## 1. Helper Arithmetic & Parallel Tree Shifting / Capping -/

private lemma par_decHeadroom_mul_le {N u : ℕ} {δ : ℝ} (hN : 1 ≤ N) (hδ : 0 ≤ δ) :
    (N : ℝ) * (1 + δ * (2 : ℝ) ^ u / (N : ℝ)) ≤
      (2 : ℝ) ^ ((u : ℝ) - decHeadroom N u δ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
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

private lemma par_ceil_div_le_mul {S N : ℕ} (hN : 1 ≤ N) :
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

private lemma par_ceil_div_le_two_rpow {S N : ℕ} {c : ℝ} (hN : 1 ≤ N) (hc : 1 ≤ c)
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

private lemma par_logb_two_pow_nat (n : ℕ) : Real.logb 2 ((2 : ℝ) ^ n) = (n : ℝ) := by
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]

private lemma par_rpow_two_ge_four_mul {t : ℝ} (ht : 16 ≤ t) : 4 * t ≤ (2 : ℝ) ^ t := by
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [four_thirds_lt_two_mul_log_two]
  have hu : 0 ≤ t / 2 := by linarith
  have hexp1 : Real.exp (t / 2) ≤ (2 : ℝ) ^ t := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    apply Real.exp_le_exp.mpr
    nlinarith
  have hsum := Real.sum_le_exp_of_nonneg hu 4
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.factorial, pow_zero, pow_one] at hsum
  have hcube : 4 * t ≤ (t / 2) ^ 3 / ((3 * (2 * (1 * 1)) : ℕ) : ℝ) := by
    push_cast; nlinarith [sq_nonneg t]
  have hnn1 : 0 ≤ (t / 2) ^ 2 / ((2 * (1 * 1) : ℕ) : ℝ) := by positivity
  linarith

private lemma par_logb_two_le_self {x : ℝ} (hx : 1 ≤ x) : Real.logb 2 x ≤ x := by
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [four_thirds_lt_two_mul_log_two]
  have h1 : x ≤ (2 : ℝ) ^ x := by
    have hexp : x ≤ Real.exp (x / 2) := by
      have hsum := Real.sum_le_exp_of_nonneg (by linarith : 0 ≤ x / 2) 3
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.factorial, pow_zero, pow_one] at hsum
      have hsq : 0 ≤ (x / 2) ^ 2 / ((2 * 1 : ℕ) : ℝ) := by positivity
      have h2 : x ≤ 1 + x / 2 + (x / 2) ^ 2 / ((2 * 1 : ℕ) : ℝ) := by
        push_cast; nlinarith [sq_nonneg (x - 2)]
      linarith
    have h2 : Real.exp (x / 2) ≤ (2 : ℝ) ^ x := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact Real.exp_le_exp.mpr (by nlinarith)
    linarith
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by linarith) h1
  rwa [Real.logb_rpow (by norm_num) (by norm_num)] at hlog

private lemma par_mul_le_pow_succ {k L : ℕ} (hk : 1 ≤ k) (hL : 2 ≤ L) :
    k * L ≤ (L + 1) ^ k := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
      have hpow : L + 1 ≤ (L + 1) ^ m := Nat.le_self_pow (by omega) (L + 1)
      calc (m + 1) * L = m * L + L := by ring
        _ ≤ (L + 1) ^ m + (L + 1) ^ m := by omega
        _ = 2 * (L + 1) ^ m := by ring
        _ ≤ (L + 1) * (L + 1) ^ m := Nat.mul_le_mul_right _ (by omega)
        _ = (L + 1) ^ (m + 1) := (pow_succ' _ m).symm

private lemma par_nat_le_two_pow (n : ℕ) : n ≤ 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ m ih =>
      have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by norm_num)
      rw [Nat.pow_succ]; omega

/-- Cap any `ParROTree` to satisfy `HasRoundWidths ws` unconditionally, while leaving trees that
already satisfy `HasRoundWidths ws` completely unchanged. -/
def capParROTree {bCell S : ℕ} : List ℕ → ParROTree bCell S → ParROTree bCell S
  | _, .halt y => .halt y
  | [], .parRead _ _ => .halt false
  | w :: rest, .parRead addrs next =>
      if addrs.length ≤ w then
        .parRead addrs (fun vals => capParROTree rest (next vals))
      else .halt false

lemma capParROTree_roundWidths {bCell S : ℕ} :
    ∀ (ws : List ℕ) (t : ParROTree bCell S), (capParROTree ws t).HasRoundWidths ws
  | ws, .halt _ => by cases ws <;> trivial
  | [], .parRead _ _ => trivial
  | w :: rest, .parRead addrs next => by
      dsimp only [capParROTree]
      split_ifs with hlen
      · exact ⟨hlen, fun vals => capParROTree_roundWidths rest (next vals)⟩
      · trivial

lemma capParROTree_eq_self {bCell S : ℕ} :
    ∀ {ws : List ℕ} {t : ParROTree bCell S}, t.HasRoundWidths ws → capParROTree ws t = t
  | ws, .halt _, _ => by cases ws <;> rfl
  | [], .parRead _ _, hw => False.elim hw
  | w :: rest, .parRead addrs next, hw => by
      dsimp only [capParROTree]
      rw [ite_eq_left hw.1]
      congr 1; funext vals
      exact capParROTree_eq_self (hw.2 vals)

/-- Shift a `ParROTree` over `C * N` cells into bank `i : Fin K` of `(K * C) * N` cells. -/
def shiftParROTree {bCell K C N : ℕ} (i : Fin K) :
    ParROTree bCell (C * N) → ParROTree bCell ((K * C) * N)
  | .halt y => .halt y
  | .parRead addrs next =>
      .parRead (addrs.map (fun a => blockEquiv K C N (i, a)))
        (fun vals => shiftParROTree i (next (fun idx => vals ⟨idx.val, by simp⟩)))

lemma shiftParROTree_roundWidths {bCell K C N : ℕ} (i : Fin K) :
    ∀ {ws : List ℕ} (t : ParROTree bCell (C * N)),
      t.HasRoundWidths ws → (shiftParROTree i t).HasRoundWidths ws
  | ws, .halt _, _ => by cases ws <;> trivial
  | [], .parRead _ _, hw => False.elim hw
  | _ :: rest, .parRead addrs next, hw =>
      ⟨by simpa [List.length_map] using hw.1,
       fun vals => shiftParROTree_roundWidths i _ (hw.2 _)⟩

lemma shiftParROTree_eval_concatMem {bCell K C N : ℕ} (i : Fin K)
    (mems : Fin K → Mem bCell (C * N)) :
    ∀ (t : ParROTree bCell (C * N)),
      (shiftParROTree i t).eval (concatMem mems) = t.eval (mems i)
  | .halt _ => rfl
  | .parRead addrs next => by
      dsimp only [shiftParROTree, ParROTree.eval]
      have harg : (fun idx : Fin addrs.length =>
          concatMem mems ((addrs.map (fun a => blockEquiv K C N (i, a)))[idx.val]'(by simp))) =
          (fun idx : Fin addrs.length => mems i addrs[idx.val]) := by
        funext idx
        simp [concatMem, Equiv.symm_apply_apply]
      rw [harg]
      exact shiftParROTree_eval_concatMem i mems (next (fun idx => mems i addrs[idx.val]))

/-- Generic `K`-bank parallel ensemble `ParCacheStruct` over `(K * C) * N` cells with
`numCache = K * 2 ^ M_ram ≤ 2 ^ (⌈log₂ K⌉ + M_ram)`. -/
noncomputable def mkParEnsembleCacheStruct {u bCell K C N M_ram : ℕ} (hK : 1 ≤ K) (ws : List ℕ)
    (mkTree : Fin K → Fin (2 ^ M_ram) → Fin (2 ^ u) → ParROTree bCell (C * N)) :
    ParCacheStruct u bCell ((K * C) * N) ws (Nat.clog 2 K + M_ram) 1 Finset.univ where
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
    shiftParROTree p.1 (capParROTree ws (mkTree p.1 p.2 x))
  hWidths v x _ := by
    dsimp only
    exact shiftParROTree_roundWidths _ _ (capParROTree_roundWidths ws _)

/-! ## 2. Proposition 10.1(2): Worst-Case Round-Profile `ws` Driver (`K`-Bank & Single) -/

private lemma par_roTree_amq_valid_of_isDeltaValid {u bCell S M_ram N : ℕ} {δ : ℝ}
    {D : ParMembershipStructure u bCell S M_ram} {M : Mem bCell S} {c : Fin (2 ^ M_ram)}
    {X : Finset (Fin (2 ^ u))} {t_of : Fin (2 ^ u) → ParROTree bCell S}
    (hN : 1 ≤ N) (hX : X.card ≤ N)
    (hvalid : IsParIODeltaValid D δ M c X)
    (heval : ∀ x : Fin (2 ^ u), (t_of x).eval M = (execParIOTree M (D.tree c (.lookup x))).2.2.1) :
    (∀ x ∈ X, (t_of x).eval M = true) ∧
    (((Finset.univ.filter (fun x : Fin (2 ^ u) => (t_of x).eval M = true)).card : ℝ) ≤
      (1 + δ * (2 : ℝ) ^ u / (N : ℝ)) * (N : ℝ)) := by
  refine ⟨fun x hx => by rw [heval x]; exact hvalid.1 x hx, ?_⟩
  have hsub : Finset.univ.filter (fun x : Fin (2 ^ u) => (t_of x).eval M = true) ⊆
      X ∪ Finset.univ.filter (fun x : Fin (2 ^ u) =>
        x ∉ X ∧ (execParIOTree M (D.tree c (.lookup x))).2.2.1 = true) := by
    intro x hx
    rw [Finset.mem_filter] at hx
    by_cases hxX : x ∈ X
    · exact Finset.mem_union_left _ hxX
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxX, by rw [← heval x]; exact hx.2⟩)
  have hcard : (Finset.univ.filter (fun x : Fin (2 ^ u) => (t_of x).eval M = true)).card ≤
      X.card + (Finset.univ.filter (fun x : Fin (2 ^ u) =>
        x ∉ X ∧ (execParIOTree M (D.tree c (.lookup x))).2.2.1 = true)).card :=
    le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
  have hcardR : ((Finset.univ.filter (fun x : Fin (2 ^ u) => (t_of x).eval M = true)).card : ℝ) ≤
      (X.card : ℝ) + ((Finset.univ.filter (fun x : Fin (2 ^ u) =>
        x ∉ X ∧ (execParIOTree M (D.tree c (.lookup x))).2.2.1 = true)).card : ℝ) := by
    exact_mod_cast hcard
  have hXR : (X.card : ℝ) ≤ (N : ℝ) := by exact_mod_cast hX
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hrhs : (1 + δ * (2 : ℝ) ^ u / (N : ℝ)) * (N : ℝ) = (N : ℝ) + δ * (2 : ℝ) ^ u := by
    field_simp [hNpos.ne']
  linarith [hvalid.2]

private structure ParFrzState (u bCell S M_ram : ℕ) where
  mem : Mem bCell S
  cache : Fin (2 ^ M_ram)
  setState : Finset (Fin (2 ^ u))
  cost : ℕ
  alive : Bool

private noncomputable def parFrzInit {u bCell S M_ram : ℕ}
    (D : ParMembershipStructure u bCell S M_ram) (M_init : Mem bCell S) (c_init : Fin (2 ^ M_ram))
    (ws : List ℕ) (δ : ℝ) : ParFrzState u bCell S M_ram :=
  let ok : Bool :=
    decide (IsParIODeltaValid D δ M_init c_init ∅ ∧
      ∀ x : Fin (2 ^ u), (D.tree c_init (.lookup x)).HasIORoundWidths ws)
  ⟨M_init, c_init, ∅, 0, ok⟩

private noncomputable def parFrzStepOne {u bCell S M_ram : ℕ}
    (D : ParMembershipStructure u bCell S M_ram) (ws : List ℕ) (δ : ℝ) (B_cc : ℕ)
    (st : ParFrzState u bCell S M_ram) (k : Fin (2 ^ u)) : ParFrzState u bCell S M_ram :=
  let X' := insert k st.setState
  if st.alive then
    let res := execParIOTree st.mem (D.tree st.cache (.insert k))
    let M' := res.1
    let c' := res.2.1
    let dc := Internal.hammingDist st.mem M'
    if st.cost + dc ≤ B_cc ∧ IsParIODeltaValid D δ M' c' X' ∧
        ∀ x : Fin (2 ^ u), (D.tree c' (.lookup x)).HasIORoundWidths ws then
      ⟨M', c', X', st.cost + dc, true⟩
    else
      ⟨st.mem, st.cache, X', st.cost, false⟩
  else
    ⟨st.mem, st.cache, X', st.cost, false⟩

private noncomputable def parFrzRun {u bCell S M_ram : ℕ}
    (D : ParMembershipStructure u bCell S M_ram) (ws : List ℕ) (δ : ℝ) (B_cc : ℕ)
    (st : ParFrzState u bCell S M_ram) : List (Fin (2 ^ u)) → ParFrzState u bCell S M_ram
  | [] => st
  | k :: rest => parFrzRun D ws δ B_cc (parFrzStepOne D ws δ B_cc st k) rest

private lemma parFrzRun_append {u bCell S M_ram : ℕ}
    (D : ParMembershipStructure u bCell S M_ram) (ws : List ℕ) (δ : ℝ) (B_cc : ℕ)
    (st : ParFrzState u bCell S M_ram) (ks₁ ks₂ : List (Fin (2 ^ u))) :
    parFrzRun D ws δ B_cc st (ks₁ ++ ks₂) =
      parFrzRun D ws δ B_cc (parFrzRun D ws δ B_cc st ks₁) ks₂ := by
  induction ks₁ generalizing st with
  | nil => rfl
  | cons k rest ih => exact ih _

private lemma parFrzStepOne_props {u bCell S M_ram : ℕ}
    (D : ParMembershipStructure u bCell S M_ram) (ws : List ℕ) (δ : ℝ) (B_cc : ℕ)
    (st : ParFrzState u bCell S M_ram) (k : Fin (2 ^ u)) (hc : st.cost ≤ B_cc) :
    let st' := parFrzStepOne D ws δ B_cc st k
    st'.cost ≤ B_cc ∧ st.cost ≤ st'.cost ∧
      Internal.hammingDist st.mem st'.mem ≤ st'.cost - st.cost ∧
      st'.setState = insert k st.setState := by
  dsimp only [parFrzStepOne]
  split_ifs with h1 h2
  · refine ⟨h2.1, Nat.le_add_right _ _, by rw [Nat.add_sub_cancel_left], rfl⟩
  · refine ⟨hc, le_rfl, by simp [Internal.hammingDist_self], rfl⟩
  · refine ⟨hc, le_rfl, by simp [Internal.hammingDist_self], rfl⟩

private lemma parFrzRun_props {u bCell S M_ram : ℕ}
    (D : ParMembershipStructure u bCell S M_ram) (ws : List ℕ) (δ : ℝ) (B_cc : ℕ)
    (st : ParFrzState u bCell S M_ram) (ks : List (Fin (2 ^ u))) (hc : st.cost ≤ B_cc) :
    let st' := parFrzRun D ws δ B_cc st ks
    st'.cost ≤ B_cc ∧ st.cost ≤ st'.cost ∧
      Internal.hammingDist st.mem st'.mem ≤ st'.cost - st.cost ∧
      st'.setState = st.setState ∪ ks.toFinset := by
  induction ks generalizing st with
  | nil =>
      refine ⟨hc, le_rfl, by simp [parFrzRun, Internal.hammingDist_self], by simp [parFrzRun]⟩
  | cons k rest ih =>
      obtain ⟨hc1, hle1, hd1, hX1⟩ := parFrzStepOne_props D ws δ B_cc st k hc
      obtain ⟨hc2, hle2, hd2, hX2⟩ := ih (parFrzStepOne D ws δ B_cc st k) hc1
      refine ⟨hc2, le_trans hle1 hle2, ?_, ?_⟩
      · have htri := Internal.hammingDist_triangle st.mem (parFrzStepOne D ws δ B_cc st k).mem
          (parFrzRun D ws δ B_cc (parFrzStepOne D ws δ B_cc st k) rest).mem
        change Internal.hammingDist st.mem
            (parFrzRun D ws δ B_cc (parFrzStepOne D ws δ B_cc st k) rest).mem ≤
          (parFrzRun D ws δ B_cc (parFrzStepOne D ws δ B_cc st k) rest).cost - st.cost
        omega
      · simp only [parFrzRun, hX2, hX1, List.toFinset_cons]
        ext x; simp

private lemma parFrzRun_eq_of_good {u bCell S M_ram : ℕ}
    (D : ParMembershipStructure u bCell S M_ram) (M_init : Mem bCell S) (c_init : Fin (2 ^ M_ram))
    (ws : List ℕ) (δ : ℝ) (B_cc : ℕ) (ks : List (Fin (2 ^ u)))
    (hgood : IsParIOGoodOnInserts D M_init c_init ws δ B_cc ks) :
    let st := parFrzRun D ws δ B_cc (parFrzInit D M_init c_init ws δ) ks
    st.alive = true ∧
      st.mem = (execParIOSeqFrom D M_init c_init ∅ (ks.map Op.insert)).1 ∧
      st.cache = (execParIOSeqFrom D M_init c_init ∅ (ks.map Op.insert)).2.1 ∧
      st.cost = parIOCellChangesFrom D M_init c_init (ks.map Op.insert) ∧
      st.setState = ks.toFinset := by
  suffices h : ∀ t : ℕ, t ≤ ks.length →
      let st := parFrzRun D ws δ B_cc (parFrzInit D M_init c_init ws δ) (ks.take t)
      st.alive = true ∧
        st.mem = (execParIOSeqFrom D M_init c_init ∅ ((ks.take t).map Op.insert)).1 ∧
        st.cache = (execParIOSeqFrom D M_init c_init ∅ ((ks.take t).map Op.insert)).2.1 ∧
        st.cost = parIOCellChangesFrom D M_init c_init ((ks.take t).map Op.insert) ∧
        st.setState = (ks.take t).toFinset by
    simpa [List.take_length] using h ks.length le_rfl
  intro t ht
  induction t with
  | zero =>
      have h0 := hgood.1 0 (Nat.zero_le _)
      simp only [List.take_zero, List.map_nil, execParIOSeqFrom, List.toFinset_nil] at h0
      refine ⟨?_, rfl, rfl, rfl, rfl⟩
      simp only [List.take_zero, parFrzRun, parFrzInit]
      exact decide_eq_true h0
  | succ t ih =>
      obtain ⟨ha, hm, hca, hc, hX⟩ := ih (by omega)
      have htake : ks.take (t + 1) = ks.take t ++ [ks[t]'(by omega)] :=
        List.take_succ_eq_append_getElem (by omega)
      rw [htake, parFrzRun_append]
      dsimp only [parFrzRun, parFrzStepOne]
      rw [ha, hm, hca, hc, hX]
      have hmap_snoc : ((ks.take t ++ [ks[t]'(by omega)]).map Op.insert) =
          (ks.take t).map Op.insert ++ [Op.insert (ks[t]'(by omega))] := List.map_append
      set prev := execParIOSeqFrom D M_init c_init ∅ ((ks.take t).map Op.insert)
      set step := execParIOTree prev.1 (D.tree prev.2.1 (.insert (ks[t]'(by omega))))
      have hmem_snoc :
          (execParIOSeqFrom D M_init c_init ∅ ((ks.take t ++ [ks[t]'(by omega)]).map Op.insert)).1 =
            step.1 := by
        rw [hmap_snoc, execParIOSeqFrom_append]; simp [execParIOSeqFrom, prev, step]
      have hcache_snoc :
          (execParIOSeqFrom D M_init c_init ∅ ((ks.take t ++ [ks[t]'(by omega)]).map Op.insert)).2.1 =
            step.2.1 := by
        rw [hmap_snoc, execParIOSeqFrom_append]; simp [execParIOSeqFrom, prev, step]
      have hcc_snoc :
          parIOCellChangesFrom D M_init c_init ((ks.take t ++ [ks[t]'(by omega)]).map Op.insert) =
            parIOCellChangesFrom D M_init c_init ((ks.take t).map Op.insert) +
              Internal.hammingDist prev.1 step.1 := by
        rw [hmap_snoc, parIOCellChangesFrom_append D M_init c_init ∅]; simp [parIOCellChangesFrom, prev, step]
      have hX_snoc : (ks.take t ++ [ks[t]'(by omega)]).toFinset =
          insert (ks[t]'(by omega)) (ks.take t).toFinset := by
        rw [List.toFinset_append, List.toFinset_cons, List.toFinset_nil, Finset.union_comm]; simp
      have hcc_le : parIOCellChangesFrom D M_init c_init
          ((ks.take t ++ [ks[t]'(by omega)]).map Op.insert) ≤ B_cc := by
        have hsplit : ks = ks.take (t + 1) ++ ks.drop (t + 1) := (List.take_append_drop _ _).symm
        have htot := hgood.2
        rw [hsplit, List.map_append, parIOCellChangesFrom_append D M_init c_init ∅, htake] at htot
        omega
      have hgood_t1 := hgood.1 (t + 1) ht
      rw [htake] at hgood_t1
      have hcond :
          parIOCellChangesFrom D M_init c_init ((ks.take t).map Op.insert) +
              Internal.hammingDist prev.1 step.1 ≤ B_cc ∧
            IsParIODeltaValid D δ step.1 step.2.1
              (insert (ks[t]'(by omega)) (ks.take t).toFinset) ∧
            ∀ x : Fin (2 ^ u), (D.tree step.2.1 (.lookup x)).HasIORoundWidths ws := by
        refine ⟨by omega, ?_, ?_⟩
        · rw [← hmem_snoc, ← hcache_snoc, ← hX_snoc]; exact hgood_t1.1
        · intro x; rw [← hcache_snoc]; exact hgood_t1.2 x
      change (if true = true then
          if parIOCellChangesFrom D M_init c_init ((ks.take t).map Op.insert) +
              Internal.hammingDist prev.1 step.1 ≤ B_cc ∧
            IsParIODeltaValid D δ step.1 step.2.1
              (insert (ks[t]'(by omega)) (ks.take t).toFinset) ∧
            ∀ x : Fin (2 ^ u), (D.tree step.2.1 (.lookup x)).HasIORoundWidths ws then
            ParFrzState.mk step.1 step.2.1 (insert (ks[t]'(by omega)) (ks.take t).toFinset)
              (parIOCellChangesFrom D M_init c_init ((ks.take t).map Op.insert) +
                Internal.hammingDist prev.1 step.1) true
          else ParFrzState.mk prev.1 prev.2.1 (insert (ks[t]'(by omega)) (ks.take t).toFinset)
              (parIOCellChangesFrom D M_init c_init ((ks.take t).map Op.insert)) false
        else _).alive = true ∧ _
      rw [ite_eq_left rfl, ite_eq_left hcond]
      exact ⟨rfl, hmem_snoc.symm, hcache_snoc.symm, hcc_snoc.symm, hX_snoc.symm⟩

private lemma par_flatten_valid_batch_seq {u : ℕ}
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
        rw [← Finset.union_assoc]; exact hset_r

private lemma par_flatten_len_eq_totalOps {u : ℕ} (H : List (Batch u)) :
    H.flatten.length = totalOps H := by
  induction H with
  | nil => rfl
  | cons b rest ih => simp [totalOps, ih]

private lemma par_totalOps_take_le {u : ℕ} (H : List (Batch u)) (i : ℕ) :
    totalOps (H.take i) ≤ totalOps H := by
  induction i generalizing H with
  | zero => simp [totalOps]
  | succ i ih =>
      cases H with
      | nil => simp [totalOps]
      | cons b rest =>
          simp only [List.take_succ_cons, totalOps, List.map_cons, List.sum_cons]
          have := ih rest
          unfold totalOps at this
          omega

private lemma par_isValidBatchSeqFrom_take {u : ℕ} (U X : Finset (Fin (2 ^ u)))
    (H : List (Batch u)) (hH : IsValidBatchSeqFrom U X H) (j : ℕ) :
    IsValidBatchSeqFrom U X (H.take j) := by
  induction j generalizing X H with
  | zero => simp [IsValidBatchSeqFrom]
  | succ j ih =>
      cases H with
      | nil => simp [IsValidBatchSeqFrom]
      | cons b rest => exact ⟨hH.1, ih (applyBatch X b) rest hH.2⟩

private lemma dite_apply_pos {p : Prop} [d : Decidable p] {α : Sort*} {t : p → α} {e : ¬ p → α}
    (h : p) {P : α → Prop} (ht : P (t h)) : P (@dite α p d t e) :=
  match d with
  | isTrue _ => ht
  | isFalse hn => False.elim (hn h)

/-- **Proposition 10.1(2) (`K`-bank parallel worst-case round-profile `ws` driver):**
Under base-`β` hypotheses for `ws`, there exists a pairwise-distinct insertion sequence `ks`
(`|ks| ≤ N`) on which no bank `i : Fin K` satisfies `IsParIOGoodOnInserts (D i) ... ws δ B_cc ks`. -/
theorem par_ensemble_io_cell_changes
    (N u bCell wEff K C : ℕ) (ws : List ℕ) (T' B_cc β M_ram : ℕ) (δ : ℝ)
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
    (hβT : 1000000 * 21 ^ ws.sum * T' ≤ β)
    (hKB : K * B_cc ≤ T' * N)
    (hB_cat : ((Nat.clog 2 K + M_ram : ℕ) : ℝ) ≤ (N : ℝ) / (β : ℝ) ^ parDExp ws)
    (hβN : β ^ parDepthExp ws ≤ N)
    (hβU : (N : ℝ) * ((K * C : ℕ) : ℝ) ^ ws.sum * (1 + δ * (2 : ℝ) ^ u / (N : ℝ)) *
      (β : ℝ) ^ parDepthExp ws ≤ (2 : ℝ) ^ u)
    (D : Fin K → ParMembershipStructure u bCell (C * N) M_ram)
    (M_init : Fin K → Mem bCell (C * N))
    (c_init : Fin K → Fin (2 ^ M_ram)) :
    ∃ ks : List (Fin (2 ^ u)),
      ks.Nodup ∧ ks.length ≤ N ∧
      ∀ i : Fin K, ¬ IsParIOGoodOnInserts (D i) (M_init i) (c_init i) ws δ B_cc ks := by
  by_contra hAll
  push Not at hAll
  let st := mkParEnsembleCacheStruct hK ws (fun i c x =>
    extractParROTree (fun _ => none) ((D i).tree c (.lookup x)))
  let Λ₀ : ℝ := 1 + δ * (2 : ℝ) ^ u / (N : ℝ)
  have hΛ₀ : 1 ≤ Λ₀ := by
    have : 0 ≤ δ * (2 : ℝ) ^ u / (N : ℝ) := by positivity
    linarith
  let runBank : Fin K → List (Batch u) → ParFrzState u bCell (C * N) M_ram := fun i H =>
    parFrzRun (D i) ws δ B_cc (parFrzInit (D i) (M_init i) (c_init i) ws δ) H.flatten
  have hGoodValid : ∀ (H : List (Batch u)) (i : Fin K),
      IsValidBatchSeqFrom Finset.univ ∅ H → totalOps H ≤ N →
      IsParIOGoodOnInserts (D i) (M_init i) (c_init i) ws δ B_cc H.flatten →
      st.IsValidState N Λ₀ (seqSetState ∅ H)
        (concatMem (fun j => (runBank j H).mem))
        (finProdFinEquiv (i, (runBank i H).cache)) := by
    intro H i hval hops hgood
    obtain ⟨_, _, hset⟩ := par_flatten_valid_batch_seq Finset.univ ∅ H hval
    rw [Finset.empty_union] at hset
    have hrun := parFrzRun_eq_of_good (D i) (M_init i) (c_init i) ws δ B_cc H.flatten hgood
    have hgi := hgood.1 H.flatten.length le_rfl
    rw [List.take_length] at hgi
    have hcardX : (seqSetState ∅ H).card ≤ N := by
      rw [← hset]
      exact le_trans (List.toFinset_card_le _) (by rw [par_flatten_len_eq_totalOps]; exact hops)
    have heval : ∀ x : Fin (2 ^ u),
        (st.rtree (finProdFinEquiv (i, (runBank i H).cache)) x).eval
          (concatMem (fun j => (runBank j H).mem)) =
        (execParIOTree (execParIOSeqFrom (D i) (M_init i) (c_init i) ∅ (H.flatten.map Op.insert)).1
          ((D i).tree (execParIOSeqFrom (D i) (M_init i) (c_init i) ∅ (H.flatten.map Op.insert)).2.1
            (.lookup x))).2.2.1 := by
      intro x
      dsimp only [st, mkParEnsembleCacheStruct]
      rw [Equiv.symm_apply_apply, shiftParROTree_eval_concatMem, hrun.2.1, hrun.2.2.1]
      have hw : (extractParROTree (fun _ => none) ((D i).tree
          (execParIOSeqFrom (D i) (M_init i) (c_init i) ∅ (H.flatten.map Op.insert)).2.1
            (.lookup x))).HasRoundWidths ws :=
        extractParROTree_roundWidths _ _ (hgi.2 x)
      rw [capParROTree_eq_self hw, extractParROTree_eval_empty]
    have hro' :
        (∀ x ∈ seqSetState ∅ H,
          (st.rtree (finProdFinEquiv (i, (runBank i H).cache)) x).eval
            (concatMem (fun j => (runBank j H).mem)) = true) ∧
        (((Finset.univ.filter fun x : Fin (2 ^ u) =>
            (st.rtree (finProdFinEquiv (i, (runBank i H).cache)) x).eval
              (concatMem (fun j => (runBank j H).mem)) = true).card : ℝ) ≤
          Λ₀ * (N : ℝ)) := by
      have hsub : Finset.univ.filter (fun x : Fin (2 ^ u) =>
          (st.rtree (finProdFinEquiv (i, (runBank i H).cache)) x).eval
            (concatMem (fun j => (runBank j H).mem)) = true) ⊆
          seqSetState ∅ H ∪ Finset.univ.filter (fun x : Fin (2 ^ u) =>
            x ∉ seqSetState ∅ H ∧
              (execParIOTree (execParIOSeqFrom (D i) (M_init i) (c_init i) ∅ (H.flatten.map Op.insert)).1
                ((D i).tree (execParIOSeqFrom (D i) (M_init i) (c_init i) ∅ (H.flatten.map Op.insert)).2.1
                  (.lookup x))).2.2.1 = true) := by
        intro x hx
        rw [Finset.mem_filter] at hx
        by_cases hxX : x ∈ seqSetState ∅ H
        · exact Finset.mem_union_left _ hxX
        · exact Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxX, by rw [← heval x]; exact hx.2⟩)
      refine ⟨fun x hx => by rw [heval x]; exact hgi.1.1 x (hset.symm ▸ hx), ?_⟩
      have hcard : (Finset.univ.filter (fun x : Fin (2 ^ u) =>
            (st.rtree (finProdFinEquiv (i, (runBank i H).cache)) x).eval
              (concatMem (fun j => (runBank j H).mem)) = true)).card ≤
          (seqSetState ∅ H).card + (Finset.univ.filter (fun x : Fin (2 ^ u) =>
            x ∉ seqSetState ∅ H ∧
              (execParIOTree (execParIOSeqFrom (D i) (M_init i) (c_init i) ∅ (H.flatten.map Op.insert)).1
                ((D i).tree (execParIOSeqFrom (D i) (M_init i) (c_init i) ∅ (H.flatten.map Op.insert)).2.1
                  (.lookup x))).2.2.1 = true)).card :=
        le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
      have hcardR : ((Finset.univ.filter (fun x : Fin (2 ^ u) =>
            (st.rtree (finProdFinEquiv (i, (runBank i H).cache)) x).eval
              (concatMem (fun j => (runBank j H).mem)) = true)).card : ℝ) ≤
          ((seqSetState ∅ H).card : ℝ) + ((Finset.univ.filter (fun x : Fin (2 ^ u) =>
            x ∉ seqSetState ∅ H ∧
              (execParIOTree (execParIOSeqFrom (D i) (M_init i) (c_init i) ∅ (H.flatten.map Op.insert)).1
                ((D i).tree (execParIOSeqFrom (D i) (M_init i) (c_init i) ∅ (H.flatten.map Op.insert)).2.1
                  (.lookup x))).2.2.1 = true)).card : ℝ) := by
        exact_mod_cast hcard
      have hXR : ((seqSetState ∅ H).card : ℝ) ≤ (N : ℝ) := by exact_mod_cast hcardX
      have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
      have hrhs : Λ₀ * (N : ℝ) = (N : ℝ) + δ * (2 : ℝ) ^ u := by
        dsimp [Λ₀]; field_simp [hNpos.ne']
      have hfp := hgi.1.2
      rw [hset] at hfp
      linarith
    refine ⟨fun x hx => hro'.1 x (Finset.mem_inter.mp hx).1, ?_⟩
    exact hro'.2
  have hInitEx : ∃ i₀ : Fin K, IsParIOGoodOnInserts (D i₀) (M_init i₀) (c_init i₀) ws δ B_cc [] :=
    hAll [] List.nodup_nil (Nat.zero_le N)
  let i₀ : Fin K := Classical.choose hInitEx
  have hi₀ : IsParIOGoodOnInserts (D i₀) (M_init i₀) (c_init i₀) ws δ B_cc [] :=
    Classical.choose_spec hInitEx
  let M₀ : Mem bCell ((K * C) * N) := concatMem M_init
  let v₀ : Fin st.numCache := finProdFinEquiv (i₀, c_init i₀)
  have hInitValid : st.IsValidState N Λ₀ ∅ M₀ v₀ := by
    have h := hGoodValid [] i₀ trivial (by simp) hi₀
    have hmEq : (fun j => (runBank j []).mem) = M_init := rfl
    have hcEq : (runBank i₀ []).cache = c_init i₀ := rfl
    simpa [M₀, v₀, hmEq, hcEq, seqSetState] using h
  let pickCache : List (Batch u) → Fin st.numCache := fun H =>
    if h : ∃ i : Fin K, IsParIOGoodOnInserts (D i) (M_init i) (c_init i) ws δ B_cc H.flatten then
      let i := Classical.choose h
      finProdFinEquiv (i, (runBank i H).cache)
    else v₀
  let P : ParOnlinePlayer st ∅ N M₀ v₀ := {
    step := fun H_pref _ bt =>
      let H_next := H_pref ++ [bt]
      (concatMem (fun j => (runBank j H_next).mem), pickCache H_next)
  }
  have hP_track : ∀ H : List (Batch u),
      P.memOf H = concatMem (fun j => (runBank j H).mem) ∧
      (H ≠ [] → P.cacheOf H = pickCache H) ∧
      P.totalCost H ≤ ∑ j : Fin K, (runBank j H).cost := by
    intro H
    induction H using List.reverseRecOn with
    | nil =>
        refine ⟨rfl, fun h => False.elim (h rfl), by simp [ParOnlinePlayer.totalCost_nil]⟩
    | append_singleton H bt ih =>
        obtain ⟨hmem_H, hcache_H, hcost_H⟩ := ih
        have hmem_s : P.memOf (H ++ [bt]) = concatMem (fun j => (runBank j (H ++ [bt])).mem) := by
          simp only [ParOnlinePlayer.memOf, ParOnlinePlayer.run_snoc, P]
        have hcache_s : H ++ [bt] ≠ [] → P.cacheOf (H ++ [bt]) = pickCache (H ++ [bt]) := by
          intro _
          simp only [ParOnlinePlayer.cacheOf, ParOnlinePlayer.run_snoc, P]
        have hcost_s : P.totalCost (H ++ [bt]) ≤ ∑ j : Fin K, (runBank j (H ++ [bt])).cost := by
          rw [P.totalCost_snoc, hmem_H, hmem_s, hammingDist_concatMem]
          have hstep : ∀ j : Fin K,
              (runBank j H).cost ≤ (runBank j (H ++ [bt])).cost ∧
              Internal.hammingDist (runBank j H).mem (runBank j (H ++ [bt])).mem ≤
                (runBank j (H ++ [bt])).cost - (runBank j H).cost := by
            intro j
            have h1 := parFrzRun_props (D j) ws δ B_cc
              (parFrzInit (D j) (M_init j) (c_init j) ws δ) H.flatten (Nat.zero_le B_cc)
            have h2 := parFrzRun_props (D j) ws δ B_cc (runBank j H) bt h1.1
            have happ : runBank j (H ++ [bt]) = parFrzRun (D j) ws δ B_cc (runBank j H) bt := by
              simp [runBank, List.flatten_append, parFrzRun_append]
            rw [happ]
            exact ⟨h2.2.1, h2.2.2.1⟩
          calc P.totalCost H + ∑ j : Fin K, Internal.hammingDist (runBank j H).mem (runBank j (H ++ [bt])).mem
              ≤ (∑ j : Fin K, (runBank j H).cost) +
                ∑ j : Fin K, ((runBank j (H ++ [bt])).cost - (runBank j H).cost) :=
                Nat.add_le_add hcost_H (Finset.sum_le_sum fun j _ => (hstep j).2)
            _ = ∑ j : Fin K, ((runBank j H).cost + ((runBank j (H ++ [bt])).cost - (runBank j H).cost)) :=
                (Finset.sum_add_distrib).symm
            _ = ∑ j : Fin K, (runBank j (H ++ [bt])).cost := by
                refine Finset.sum_congr rfl fun j _ => ?_
                have := (hstep j).1; omega
        exact ⟨hmem_s, hcache_s, hcost_s⟩
  have hKC1 : 1 ≤ K * C := Nat.mul_pos (by omega) (by omega)
  have hN'lo : (N : ℝ) / (β : ℝ) ^ (1 : ℕ) ≤ (N : ℝ) := by
    rw [pow_one]
    exact div_le_self (Nat.cast_nonneg N) (by exact_mod_cast (show 1 ≤ β by omega))
  obtain ⟨H, hHval, _hHlen, hHwin⟩ :=
    par_inductive_depth_lower_bound ws (C := K * C) (kC := 0) (T' := T')
      (a := 0) (b := 1) (c := 0) (lam := 0) (β := β) (Λ₀ := Λ₀)
      hN hKC1 hT' hβ1 hw24 hbCell_le hlogS_le hβwEff hβT hΛ₀ hβN
      (by simpa [Nat.zero_add, parDepthExp, Λ₀] using hβU)
      st N Λ₀ (by omega) hN'lo le_rfl (by simp) le_rfl
      hB_cat hΛ₀ (by simp) (by simp) ∅ (by simp) M₀ v₀ hInitValid P
  rcases hHwin with ⟨i, hi1, hi2, hnv⟩ | hcost_gt
  · have htake_val : IsValidBatchSeqFrom Finset.univ ∅ (H.take i) :=
      par_isValidBatchSeqFrom_take Finset.univ ∅ H hHval.2.2 i
    have htake_ops : totalOps (H.take i) ≤ N :=
      le_trans (par_totalOps_take_le H i) hHval.2.1
    obtain ⟨hnd, _, _⟩ := par_flatten_valid_batch_seq Finset.univ ∅ (H.take i) htake_val
    have hlen_fl : (H.take i).flatten.length ≤ N := by
      rw [par_flatten_len_eq_totalOps]; exact htake_ops
    have hex : ∃ j : Fin K, IsParIOGoodOnInserts (D j) (M_init j) (c_init j) ws δ B_cc
        (H.take i).flatten := hAll (H.take i).flatten hnd hlen_fl
    have hne : H.take i ≠ [] := by
      intro h0; have := congrArg List.length h0
      rw [List.length_take_of_le hi2] at this; simp at this; omega
    obtain ⟨hmem_i, hcache_i, _⟩ := hP_track (H.take i)
    rw [hmem_i, hcache_i hne] at hnv
    have hpick_valid :
        st.IsValidState N Λ₀ (seqSetState ∅ (H.take i))
          (concatMem (fun j => (runBank j (H.take i)).mem)) (pickCache (H.take i)) := by
      dsimp only [pickCache]
      exact dite_apply_pos hex
        (hGoodValid (H.take i) (Classical.choose hex) htake_val htake_ops (Classical.choose_spec hex))
    exact hnv hpick_valid
  · have hcost_le : P.totalCost H ≤ K * B_cc := by
      calc P.totalCost H
          ≤ ∑ j : Fin K, (runBank j H).cost := (hP_track H).2.2
        _ ≤ ∑ _j : Fin K, B_cc := Finset.sum_le_sum fun j _ =>
            (parFrzRun_props (D j) ws δ B_cc (parFrzInit (D j) (M_init j) (c_init j) ws δ)
              H.flatten (Nat.zero_le B_cc)).1
        _ = K * B_cc := by simp
    omega

/-- **Proposition 10.1(2) (Single-structure `K = 1` worst-case round-profile `ws` driver):** -/
theorem par_worst_case_io_lower_bound
    (N u bCell wEff C : ℕ) (ws : List ℕ) (T' β M_ram : ℕ) (δ : ℝ)
    (hN : 16 ≤ N)
    (hC : 1 ≤ C)
    (hT' : 1 ≤ T')
    (hδ : 0 ≤ δ)
    (hβ1 : 1000000 ≤ β)
    (hw24 : 24 ≤ wEff)
    (hbCell_le : bCell ≤ wEff)
    (hlogS_le : 2 * Nat.clog 2 (C * N + 1) ≤ wEff)
    (hβwEff : wEff ≤ β)
    (hβT : 1000000 * 21 ^ ws.sum * T' ≤ β)
    (hMram : (M_ram : ℝ) ≤ (N : ℝ) / (β : ℝ) ^ parDExp ws)
    (hβN : β ^ parDepthExp ws ≤ N)
    (hβU : (N : ℝ) * (C : ℝ) ^ ws.sum * (1 + δ * (2 : ℝ) ^ u / (N : ℝ)) *
      (β : ℝ) ^ parDepthExp ws ≤ (2 : ℝ) ^ u)
    (D : ParMembershipStructure u bCell (C * N) M_ram)
    (M_init : Mem bCell (C * N)) (c_init : Fin (2 ^ M_ram)) :
    ∃ ks : List (Fin (2 ^ u)),
      ks.Nodup ∧ ks.length ≤ N ∧
      ¬ IsParIOGoodOnInserts D M_init c_init ws δ (T' * N) ks := by
  obtain ⟨ks, hnd, hlen, hno⟩ :=
    par_ensemble_io_cell_changes N u bCell wEff 1 C ws T' (T' * N) β M_ram δ
      hN le_rfl hC hT' hδ hβ1 hw24 hbCell_le (by simpa using hlogS_le) hβwEff hβT
      (by simp) (by simpa using hMram) hβN (by simpa using hβU)
      (fun _ => D) (fun _ => M_init) (fun _ => c_init)
  exact ⟨ks, hnd, hlen, hno ⟨0, Nat.zero_lt_one⟩⟩

/-! ## 3. Proposition 10.1(3): Single-Structure Symmetric Amortized Driver (`K = 1`) -/

private lemma par_allSteps_append_iff {u bCell S M_ram : ℕ}
    (D : ParMembershipStructure u bCell S M_ram) (δ : ℝ)
    (M : Mem bCell S) (c : Fin (2 ^ M_ram)) (X : Finset (Fin (2 ^ u)))
    (seq₁ seq₂ : List (Op u)) :
    allStepsParIODeltaValidFrom D δ M c X (seq₁ ++ seq₂) ↔
      allStepsParIODeltaValidFrom D δ M c X seq₁ ∧
      let r1 := execParIOSeqFrom D M c X seq₁
      allStepsParIODeltaValidFrom D δ r1.1 r1.2.1 r1.2.2.1 seq₂ := by
  induction seq₁ generalizing M c X with
  | nil =>
      constructor
      · intro h
        refine ⟨?_, h⟩
        cases seq₂ with
        | nil => exact h
        | cons _ _ => exact h.1
      · rintro ⟨_, h2⟩; exact h2
  | cons σ rest ih =>
      dsimp only [List.cons_append, allStepsParIODeltaValidFrom, execParIOSeqFrom]
      rw [ih]
      tauto

private lemma par_execParIOSeqFrom_set {u bCell S M_ram : ℕ}
    (D : ParMembershipStructure u bCell S M_ram)
    (M : Mem bCell S) (c : Fin (2 ^ M_ram)) (X : Finset (Fin (2 ^ u))) (seq : List (Op u)) :
    (execParIOSeqFrom D M c X seq).2.2.1 = applyOps X seq := by
  induction seq generalizing M c X with
  | nil => rfl
  | cons σ rest ih => exact ih _ _ (applyOp X σ)

private lemma par_isOnlyLookups_replicate {u : ℕ} (k : ℕ) (x : Fin (2 ^ u)) :
    IsOnlyLookups (List.replicate k (Op.lookup x)) := by
  induction k with
  | zero => trivial
  | succ _ ih => exact ih

private lemma par_isDeleteFree_of_onlyLookups {u : ℕ}
    (X : Finset (Fin (2 ^ u))) (lkp : List (Op u)) (hl : IsOnlyLookups lkp) :
    IsDeleteFreeDistinctFrom X lkp := by
  induction lkp with
  | nil => trivial
  | cons σ rest ih => cases σ with
    | lookup _ => exact ih hl
    | insert _ => exact False.elim hl
    | delete _ => exact False.elim hl

private lemma par_isValidSeq_of_onlyLookups {u : ℕ} (N : ℕ)
    (X : Finset (Fin (2 ^ u))) (lkp : List (Op u)) (hl : IsOnlyLookups lkp)
    (hX : X.card ≤ N) : IsValidSeqFrom N X lkp := by
  induction lkp with
  | nil => trivial
  | cons σ rest ih => cases σ with
    | lookup _ => exact ⟨hX, ih hl⟩
    | insert _ => exact False.elim hl
    | delete _ => exact False.elim hl

private lemma par_applyOps_of_onlyLookups {u : ℕ}
    (X : Finset (Fin (2 ^ u))) (lkp : List (Op u)) (hl : IsOnlyLookups lkp) :
    applyOps X lkp = X := by
  induction lkp with
  | nil => rfl
  | cons σ rest ih => cases σ with
    | lookup _ => exact ih hl
    | insert _ => exact False.elim hl
    | delete _ => exact False.elim hl

private lemma par_numLookups_of_onlyLookups {u : ℕ} (lkp : List (Op u)) (hl : IsOnlyLookups lkp) :
    numLookups lkp = lkp.length := by
  induction lkp with
  | nil => rfl
  | cons σ rest ih => cases σ with
    | lookup _ =>
        have h := ih hl
        simp only [numLookups, List.countP_cons, ↓reduceIte, List.length_cons] at h ⊢
        omega
    | insert _ => exact False.elim hl
    | delete _ => exact False.elim hl

private lemma par_applyOps_batchOps {u : ℕ} (X : Finset (Fin (2 ^ u))) (b : Batch u) :
    applyOps X (batchOps b) = applyBatch X b := by
  induction b generalizing X with
  | nil => simp [batchOps, applyBatch]
  | cons x rest ih =>
      simp only [batchOps, List.map_cons, applyOps_cons, applyOp]
      rw [← batchOps, ih (insert x X)]
      ext y; simp [applyBatch]

private lemma par_isDeleteFree_batchOps {u : ℕ} (X : Finset (Fin (2 ^ u)))
    (b : Batch u) (hnodup : b.Nodup) (hdisj : ∀ x ∈ b, x ∉ X) :
    IsDeleteFreeDistinctFrom X (batchOps b) := by
  induction b generalizing X with
  | nil => trivial
  | cons x rest ih =>
      rw [List.nodup_cons] at hnodup
      refine ⟨hdisj x List.mem_cons_self, ih (insert x X) hnodup.2 fun y hy => ?_⟩
      simp only [Finset.mem_insert, not_or]
      exact ⟨fun heq => hnodup.1 (heq ▸ hy), hdisj y (List.mem_cons_of_mem x hy)⟩

private lemma par_isValidSeq_batchOps {u : ℕ} (N : ℕ) (X : Finset (Fin (2 ^ u)))
    (b : Batch u) (hcard : X.card + b.length ≤ N) :
    IsValidSeqFrom N X (batchOps b) := by
  induction b generalizing X with
  | nil => trivial
  | cons x rest ih =>
      have h1 : (insert x X).card ≤ X.card + 1 := Finset.card_insert_le x X
      simp only [List.length_cons] at hcard
      refine ⟨by simp only [applyOp]; omega, ih (insert x X) (by omega)⟩

private lemma par_isValidSeqFrom_append {u : ℕ} (N : ℕ) (X : Finset (Fin (2 ^ u)))
    (s₁ s₂ : List (Op u)) :
    IsValidSeqFrom N X (s₁ ++ s₂) ↔
      IsValidSeqFrom N X s₁ ∧ IsValidSeqFrom N (applyOps X s₁) s₂ := by
  induction s₁ generalizing X with
  | nil => simp [IsValidSeqFrom, applyOps]
  | cons σ rest ih =>
      dsimp only [List.cons_append, IsValidSeqFrom, applyOps]
      rw [ih]; tauto

private lemma par_isDeleteFreeFrom_append {u : ℕ} (X : Finset (Fin (2 ^ u)))
    (s₁ s₂ : List (Op u)) :
    IsDeleteFreeDistinctFrom X (s₁ ++ s₂) ↔
      IsDeleteFreeDistinctFrom X s₁ ∧ IsDeleteFreeDistinctFrom (applyOps X s₁) s₂ := by
  induction s₁ generalizing X with
  | nil => simp [IsDeleteFreeDistinctFrom, applyOps]
  | cons σ rest ih =>
      cases σ with
      | insert x =>
          dsimp only [List.cons_append, IsDeleteFreeDistinctFrom, applyOps, applyOp]
          rw [ih]; tauto
      | delete x => simp [IsDeleteFreeDistinctFrom]
      | lookup x =>
          dsimp only [List.cons_append, IsDeleteFreeDistinctFrom, applyOps, applyOp]
          exact ih X

private lemma par_card_seqSetState_le {u : ℕ} (X : Finset (Fin (2 ^ u))) (H : List (Batch u)) :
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

private noncomputable def findParSlowKey {u bCell S M_ram : ℕ}
    (D : ParMembershipStructure u bCell S M_ram) (L : ℕ)
    (M : Mem bCell S) (c : Fin (2 ^ M_ram)) : Option (Fin (2 ^ u)) :=
  if h : ∃ x : Fin (2 ^ u), L < (execParIOTree M (D.tree c (.lookup x))).2.2.2 then
    some (Classical.choose h)
  else none

private lemma findParSlowKey_none_iff {u bCell S M_ram : ℕ}
    (D : ParMembershipStructure u bCell S M_ram) (L : ℕ)
    (M : Mem bCell S) (c : Fin (2 ^ M_ram)) :
    findParSlowKey D L M c = none ↔
      ∀ x : Fin (2 ^ u), (execParIOTree M (D.tree c (.lookup x))).2.2.2 ≤ L := by
  unfold findParSlowKey
  split_ifs with h
  · constructor
    · intro h0; cases h0
    · intro hall; rcases h with ⟨x, hlt⟩; have := hall x; omega
  · push Not at h; simp [h]

private lemma findParSlowKey_some {u bCell S M_ram : ℕ}
    (D : ParMembershipStructure u bCell S M_ram) (L : ℕ)
    (M : Mem bCell S) (c : Fin (2 ^ M_ram)) {x : Fin (2 ^ u)}
    (h : findParSlowKey D L M c = some x) :
    L < (execParIOTree M (D.tree c (.lookup x))).2.2.2 := by
  unfold findParSlowKey at h
  split_ifs at h with hex
  · cases h; exact Classical.choose_spec hex

private noncomputable def parCleanLoop {u bCell S M_ram : ℕ}
    (D : ParMembershipStructure u bCell S M_ram) (L : ℕ) :
    ℕ → Mem bCell S → Fin (2 ^ M_ram) → List (Op u) × Mem bCell S × Fin (2 ^ M_ram) × ℕ × ℕ
  | 0, M, c => ([], M, c, 0, 0)
  | rem + 1, M, c =>
      match findParSlowKey D L M c with
      | none => ([], M, c, rem + 1, 0)
      | some x =>
          let r1 := execParIOTree M (D.tree c (.lookup x))
          let r2 := parCleanLoop D L rem r1.1 r1.2.1
          (Op.lookup x :: r2.1, r2.2.1, r2.2.2.1, r2.2.2.2.1, r1.2.2.2 + r2.2.2.2.2)

private lemma parCleanLoop_spec {u bCell S M_ram : ℕ}
    (D : ParMembershipStructure u bCell S M_ram) (L rem : ℕ)
    (M : Mem bCell S) (c : Fin (2 ^ M_ram)) (X : Finset (Fin (2 ^ u))) :
    let r := parCleanLoop D L rem M c
    IsOnlyLookups r.1 ∧
    r.2.2.2.1 + r.1.length = rem ∧
    (execParIOSeqFrom D M c X r.1).1 = r.2.1 ∧
    (execParIOSeqFrom D M c X r.1).2.1 = r.2.2.1 ∧
    (execParIOSeqFrom D M c X r.1).2.2.1 = X ∧
    (execParIOSeqFrom D M c X r.1).2.2.2.2 = r.2.2.2.2 ∧
    (L + 1) * r.1.length ≤ r.2.2.2.2 ∧
    (0 < r.2.2.2.1 →
      ∀ x : Fin (2 ^ u), (execParIOTree r.2.1 (D.tree r.2.2.1 (.lookup x))).2.2.2 ≤ L) := by
  induction rem generalizing M c with
  | zero => simp [parCleanLoop, IsOnlyLookups, execParIOSeqFrom]
  | succ rem ih =>
      simp only [parCleanLoop]
      cases hfind : findParSlowKey D L M c with
      | none =>
          refine ⟨trivial, by simp, rfl, rfl, rfl, rfl, by simp, fun _ =>
            (findParSlowKey_none_iff D L M c).mp hfind⟩
      | some x =>
          have hslow := findParSlowKey_some D L M c hfind
          have hrec := ih (execParIOTree M (D.tree c (.lookup x))).1
            (execParIOTree M (D.tree c (.lookup x))).2.1
          refine ⟨hrec.1, ?_, ?_, ?_, ?_, ?_, ?_, hrec.2.2.2.2.2.2.2⟩
          · simp only [List.length_cons]; have := hrec.2.1; omega
          · simpa [execParIOSeqFrom, applyOp] using hrec.2.2.1
          · simpa [execParIOSeqFrom, applyOp] using hrec.2.2.2.1
          · simpa [execParIOSeqFrom, applyOp] using hrec.2.2.2.2.1
          · simp only [execParIOSeqFrom, applyOp]; have := hrec.2.2.2.2.2.1; omega
          · simp only [List.length_cons, Nat.mul_succ]; have := hrec.2.2.2.2.2.2.1; omega

private noncomputable def applyParCleanBatch {u bCell S M_ram : ℕ}
    (D : ParMembershipStructure u bCell S M_ram) (L : ℕ)
    (M : Mem bCell S) (c : Fin (2 ^ M_ram)) (rem : ℕ) (b : Batch u) :
    List (Op u) × Mem bCell S × Fin (2 ^ M_ram) × ℕ × ℕ :=
  let bOps := batchOps b
  let rB := execParIOSeqFrom D M c ∅ bOps
  let rC := parCleanLoop D L rem rB.1 rB.2.1
  (bOps ++ rC.1, rC.2.1, rC.2.2.1, rC.2.2.2.1, rB.2.2.2.2 + rC.2.2.2.2)

private noncomputable def runParCleanAux {u bCell S M_ram : ℕ}
    (D : ParMembershipStructure u bCell S M_ram) (L : ℕ) :
    List (Op u) → Mem bCell S → Fin (2 ^ M_ram) → ℕ → ℕ → List (Batch u) →
    List (Op u) × Mem bCell S × Fin (2 ^ M_ram) × ℕ × ℕ
  | log, M, c, rem, tot, [] => (log, M, c, rem, tot)
  | log, M, c, rem, tot, b :: rest =>
      let r := applyParCleanBatch D L M c rem b
      runParCleanAux D L (log ++ r.1) r.2.1 r.2.2.1 r.2.2.2.1 (tot + r.2.2.2.2) rest

private noncomputable def runParClean {u bCell S M_ram : ℕ}
    (D : ParMembershipStructure u bCell S M_ram) (M_init : Mem bCell S) (c_init : Fin (2 ^ M_ram))
    (L N : ℕ) (H : List (Batch u)) :
    List (Op u) × Mem bCell S × Fin (2 ^ M_ram) × ℕ × ℕ :=
  let r0 := parCleanLoop D L N M_init c_init
  runParCleanAux D L r0.1 r0.2.1 r0.2.2.1 r0.2.2.2.1 r0.2.2.2.2 H

private lemma runParCleanAux_append {u bCell S M_ram : ℕ}
    (D : ParMembershipStructure u bCell S M_ram) (L : ℕ)
    (log : List (Op u)) (M : Mem bCell S) (c : Fin (2 ^ M_ram))
    (rem tot : ℕ) (H₁ H₂ : List (Batch u)) :
    runParCleanAux D L log M c rem tot (H₁ ++ H₂) =
      let s := runParCleanAux D L log M c rem tot H₁
      runParCleanAux D L s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2 H₂ := by
  induction H₁ generalizing log M c rem tot with
  | nil => rfl
  | cons b rest ih => exact ih _ _ _ _ _

private lemma runParClean_snoc {u bCell S M_ram : ℕ}
    (D : ParMembershipStructure u bCell S M_ram) (M_init : Mem bCell S) (c_init : Fin (2 ^ M_ram))
    (L N : ℕ) (H : List (Batch u)) (b : Batch u) :
    runParClean D M_init c_init L N (H ++ [b]) =
      let s := runParClean D M_init c_init L N H
      let r := applyParCleanBatch D L s.2.1 s.2.2.1 s.2.2.2.1 b
      (s.1 ++ r.1, r.2.1, r.2.2.1, r.2.2.2.1, s.2.2.2.2 + r.2.2.2.2) := by
  simp only [runParClean, runParCleanAux_append, runParCleanAux]

private lemma runParClean_inv {u bCell S M_ram : ℕ}
    (D : ParMembershipStructure u bCell S M_ram) (M_init : Mem bCell S) (c_init : Fin (2 ^ M_ram))
    (L N : ℕ) (H : List (Batch u))
    (hHval : IsValidBatchSeqFrom Finset.univ ∅ H) (hHops : totalOps H ≤ N) :
    let s := runParClean D M_init c_init L N H
    let lkps := N - s.2.2.2.1
    IsValidSeqFrom N ∅ s.1 ∧
    IsDeleteFreeDistinct s.1 ∧
    applyOps ∅ s.1 = seqSetState ∅ H ∧
    s.2.2.2.1 ≤ N ∧
    s.1.length = totalOps H + lkps ∧
    (execParIOSeqFrom D M_init c_init ∅ s.1).1 = s.2.1 ∧
    (execParIOSeqFrom D M_init c_init ∅ s.1).2.1 = s.2.2.1 ∧
    (execParIOSeqFrom D M_init c_init ∅ s.1).2.2.2.2 = s.2.2.2.2 ∧
    (L + 1) * lkps ≤ s.2.2.2.2 ∧
    (0 < s.2.2.2.1 →
      ∀ x : Fin (2 ^ u), (execParIOTree s.2.1 (D.tree s.2.2.1 (.lookup x))).2.2.2 ≤ L) := by
  induction H using List.reverseRecOn with
  | nil =>
      have hc := parCleanLoop_spec D L N M_init c_init ∅
      dsimp only [runParClean, runParCleanAux]
      have hlen : (parCleanLoop D L N M_init c_init).1.length =
          N - (parCleanLoop D L N M_init c_init).2.2.2.1 := by omega
      refine ⟨par_isValidSeq_of_onlyLookups N ∅ _ hc.1 (by simp),
        par_isDeleteFree_of_onlyLookups ∅ _ hc.1,
        par_applyOps_of_onlyLookups ∅ _ hc.1, by omega,
        by simp [totalOps, hlen], hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.2.1,
        by rw [← hlen]; exact hc.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2⟩
  | append_singleton H bt ih =>
      have hHval_pre : IsValidBatchSeqFrom Finset.univ ∅ H :=
        by simpa [List.take_left] using par_isValidBatchSeqFrom_take Finset.univ ∅ (H ++ [bt]) hHval H.length
      have hHops_pre : totalOps H ≤ N := by
        have : totalOps (H ++ [bt]) = totalOps H + bt.length := by simp [totalOps]
        omega
      obtain ⟨hvs, hdf, happ, hrem_le, hlen, hm, hc, hp, hcl_lb, hclean⟩ := ih hHval_pre hHops_pre
      have hbt_val : IsValidBatch Finset.univ (seqSetState ∅ H) bt := by
        have h1 := (IsValidBatchSeqFrom_append Finset.univ ∅ H [bt]).mp hHval
        exact h1.2.1
      rw [runParClean_snoc]
      set s := runParClean D M_init c_init L N H
      set rB := execParIOSeqFrom D s.2.1 s.2.2.1 ∅ (batchOps bt)
      set rC := parCleanLoop D L s.2.2.2.1 rB.1 rB.2.1
      have hrc := parCleanLoop_spec D L s.2.2.2.1 rB.1 rB.2.1 (applyBatch (seqSetState ∅ H) bt)
      dsimp only at hvs hdf happ hrem_le hlen hm hc hp hcl_lb hclean hrc
      change _ at hrc
      have hseq_b :
          (execParIOSeqFrom D M_init c_init ∅ (s.1 ++ batchOps bt)).1 = rB.1 ∧
          (execParIOSeqFrom D M_init c_init ∅ (s.1 ++ batchOps bt)).2.1 = rB.2.1 ∧
          (execParIOSeqFrom D M_init c_init ∅ (s.1 ++ batchOps bt)).2.2.2.2 = s.2.2.2.2 + rB.2.2.2.2 := by
        have heq_set : ∀ (X₁ X₂ : Finset (Fin (2 ^ u))) (ops : List (Op u)),
            (execParIOSeqFrom D s.2.1 s.2.2.1 X₁ ops).1 =
              (execParIOSeqFrom D s.2.1 s.2.2.1 X₂ ops).1 ∧
            (execParIOSeqFrom D s.2.1 s.2.2.1 X₁ ops).2.1 =
              (execParIOSeqFrom D s.2.1 s.2.2.1 X₂ ops).2.1 ∧
            (execParIOSeqFrom D s.2.1 s.2.2.1 X₁ ops).2.2.2.2 =
              (execParIOSeqFrom D s.2.1 s.2.2.1 X₂ ops).2.2.2.2 := by
          intro X₁ X₂ ops
          induction ops generalizing X₁ X₂ with
          | nil => exact ⟨rfl, rfl, rfl⟩
          | cons σ rest ih_o =>
              have hind : ∀ M' c' X₁' X₂',
                  (execParIOSeqFrom D M' c' X₁' rest).1 = (execParIOSeqFrom D M' c' X₂' rest).1 ∧
                  (execParIOSeqFrom D M' c' X₁' rest).2.1 = (execParIOSeqFrom D M' c' X₂' rest).2.1 ∧
                  (execParIOSeqFrom D M' c' X₁' rest).2.2.2.2 = (execParIOSeqFrom D M' c' X₂' rest).2.2.2.2 := by
                clear ih_o X₁ X₂
                induction rest with
                | nil => intro M' c' X₁' X₂'; exact ⟨rfl, rfl, rfl⟩
                | cons σ' rest' ih_r =>
                    intro M' c' X₁' X₂'
                    have h := ih_r (execParIOTree M' (D.tree c' σ')).1
                      (execParIOTree M' (D.tree c' σ')).2.1 (applyOp X₁' σ') (applyOp X₂' σ')
                    exact ⟨h.1, h.2.1, by simp [execParIOSeqFrom, h.2.2]⟩
              have h := hind (execParIOTree s.2.1 (D.tree s.2.2.1 σ)).1
                (execParIOTree s.2.1 (D.tree s.2.2.1 σ)).2.1 (applyOp X₁ σ) (applyOp X₂ σ)
              exact ⟨h.1, h.2.1, by simp [execParIOSeqFrom, h.2.2]⟩
        rw [execParIOSeqFrom_append, hm, hc, hp]
        have hind := heq_set (execParIOSeqFrom D M_init c_init ∅ s.1).2.2.1 ∅ (batchOps bt)
        exact ⟨hind.1, hind.2.1, by dsimp only; rw [hind.2.2]⟩
      have hseq_all :
          (execParIOSeqFrom D M_init c_init ∅ (s.1 ++ (batchOps bt ++ rC.1))).1 = rC.2.1 ∧
          (execParIOSeqFrom D M_init c_init ∅ (s.1 ++ (batchOps bt ++ rC.1))).2.1 = rC.2.2.1 ∧
          (execParIOSeqFrom D M_init c_init ∅ (s.1 ++ (batchOps bt ++ rC.1))).2.2.2.2 =
            s.2.2.2.2 + (rB.2.2.2.2 + rC.2.2.2.2) := by
        rw [← List.append_assoc, execParIOSeqFrom_append, hseq_b.1, hseq_b.2.1, hseq_b.2.2]
        have hXeq : (execParIOSeqFrom D M_init c_init ∅ (s.1 ++ batchOps bt)).2.2.1 =
            applyBatch (seqSetState ∅ H) bt := by
          rw [par_execParIOSeqFrom_set, applyOps_append, happ, par_applyOps_batchOps]
        rw [hXeq]
        refine ⟨hrc.2.2.1, hrc.2.2.2.1, ?_⟩
        dsimp only
        have hrp : (execParIOSeqFrom D rB.1 rB.2.1 (applyBatch (seqSetState ∅ H) bt) rC.1).2.2.2.2 =
            rC.2.2.2.2 := hrc.2.2.2.2.2.1
        rw [hrp]; omega
      have hcard_pre : (seqSetState ∅ H).card + bt.length ≤ N := by
        have h1 := par_card_seqSetState_le ∅ H
        have h2 : totalOps (H ++ [bt]) = totalOps H + bt.length := by simp [totalOps]
        simp only [Finset.card_empty, zero_add] at h1
        omega
      have hcard_post : (applyBatch (seqSetState ∅ H) bt).card ≤ N := by
        have h1 : (applyBatch (seqSetState ∅ H) bt).card ≤ (seqSetState ∅ H).card + bt.length :=
          le_trans (Finset.card_union_le _ _) (Nat.add_le_add_left (List.toFinset_card_le bt) _)
        omega
      have happ_all : applyOps ∅ (s.1 ++ (batchOps bt ++ rC.1)) = seqSetState ∅ (H ++ [bt]) := by
        rw [applyOps_append, applyOps_append, happ, par_applyOps_batchOps,
          par_applyOps_of_onlyLookups _ _ hrc.1, seqSetState_append]
        rfl
      have hvs_all : IsValidSeqFrom N ∅ (s.1 ++ (batchOps bt ++ rC.1)) := by
        rw [par_isValidSeqFrom_append, par_isValidSeqFrom_append, happ, par_applyOps_batchOps]
        exact ⟨hvs, par_isValidSeq_batchOps N _ bt hcard_pre,
          par_isValidSeq_of_onlyLookups N _ _ hrc.1 hcard_post⟩
      have hdf_all : IsDeleteFreeDistinct (s.1 ++ (batchOps bt ++ rC.1)) := by
        unfold IsDeleteFreeDistinct
        rw [par_isDeleteFreeFrom_append, par_isDeleteFreeFrom_append, happ, par_applyOps_batchOps]
        exact ⟨hdf, par_isDeleteFree_batchOps _ bt hbt_val.2.1 (fun x hx => (hbt_val.2.2 x hx).2),
          par_isDeleteFree_of_onlyLookups _ _ hrc.1⟩
      have hrc_len : rC.2.2.2.1 + rC.1.length = s.2.2.2.1 := hrc.2.1
      have hrc_lb : (L + 1) * rC.1.length ≤ rC.2.2.2.2 := hrc.2.2.2.2.2.2.1
      have hrem_all : rC.2.2.2.1 ≤ N := by omega
      have hlen_all : (s.1 ++ (batchOps bt ++ rC.1)).length =
          totalOps (H ++ [bt]) + (N - rC.2.2.2.1) := by
        have hbt_len : (batchOps bt).length = bt.length := by simp [batchOps]
        have htot : totalOps (H ++ [bt]) = totalOps H + bt.length := by simp [totalOps]
        simp only [List.length_append, hbt_len]
        omega
      have hcl_all : (L + 1) * (N - rC.2.2.2.1) ≤ s.2.2.2.2 + (rB.2.2.2.2 + rC.2.2.2.2) := by
        have hsplit : N - rC.2.2.2.1 = (N - s.2.2.2.1) + rC.1.length := by omega
        rw [hsplit, Nat.mul_add]
        omega
      exact ⟨hvs_all, hdf_all, happ_all, hrem_all, hlen_all, hseq_all.1, hseq_all.2.1,
        hseq_all.2.2, hcl_all, hrc.2.2.2.2.2.2.2⟩

/-- **Proposition 10.1(3) (Single-structure `K = 1` symmetric amortized driver for arbitrary `ws`):**
If every lookup tree truncated at `2 * T` probes satisfies `HasRoundWidths ws`, then under the
base-`β` hypotheses with `T' = 2 * T`, there exists a valid delete-free distinct sequence `seq`
with `N ≤ seq.length ≤ 2 * N` on which `D` fails `δ`-AMQ amortized execution within `T`. -/
theorem par_symmetric_amortized_lower_bound
    (N u bCell wEff C T β M_ram : ℕ) (ws : List ℕ) (δ : ℝ)
    (hN : 16 ≤ N)
    (hC : 1 ≤ C)
    (hT : 1 ≤ T)
    (hδ : 0 ≤ δ)
    (hβ1 : 1000000 ≤ β)
    (hw24 : 24 ≤ wEff)
    (hbCell_le : bCell ≤ wEff)
    (hlogS_le : 2 * Nat.clog 2 (C * N + 1) ≤ wEff)
    (hβwEff : wEff ≤ β)
    (hβT : 1000000 * 21 ^ ws.sum * (2 * T) ≤ β)
    (hMram : (M_ram : ℝ) ≤ (N : ℝ) / (β : ℝ) ^ parDExp ws)
    (hβN : β ^ parDepthExp ws ≤ N)
    (hβU : (N : ℝ) * (C : ℝ) ^ ws.sum * (1 + δ * (2 : ℝ) ^ u / (N : ℝ)) *
      (β : ℝ) ^ parDepthExp ws ≤ (2 : ℝ) ^ u)
    (D : ParMembershipStructure u bCell (C * N) M_ram)
    (hWidths : ∀ (c : Fin (2 ^ M_ram)) (x : Fin (2 ^ u)),
      (extractTruncParROTree (2 * T) (fun _ => none) (D.tree c (.lookup x))).HasRoundWidths ws)
    (M_init : Mem bCell (C * N)) (c_init : Fin (2 ^ M_ram)) :
    ∃ seq : List (Op u),
      IsValidSeq N u seq ∧
      IsDeleteFreeDistinct seq ∧
      N ≤ seq.length ∧ seq.length ≤ 2 * N ∧
      ¬ CorrectlyExecutesParIODeltaAMQWithinAmortizedFrom D M_init c_init δ seq (T : ℝ) := by
  by_contra hAll
  push Not at hAll
  let L : ℕ := 2 * T
  let Λ₀ : ℝ := 1 + δ * (2 : ℝ) ^ u / (N : ℝ)
  have hΛ₀ : 1 ≤ Λ₀ := by
    have : 0 ≤ δ * (2 : ℝ) ^ u / (N : ℝ) := by positivity
    linarith
  let st : ParCacheStruct u bCell (C * N) ws M_ram 1 Finset.univ := {
    numCache := 2 ^ M_ram
    hNumPos := Nat.pos_of_ne_zero (by positivity)
    hNumLe := le_rfl
    active := fun _ => Finset.univ
    hActiveSub := fun _ => Finset.Subset.refl _
    hActiveCard := fun _ => by simp
    rtree := fun c x => extractTruncParROTree L (fun _ => none) (D.tree c (.lookup x))
    hWidths := fun c x _ => hWidths c x
  }
  have hCleanGood : ∀ H : List (Batch u),
      IsValidBatchSeqFrom Finset.univ ∅ H → totalOps H ≤ N - 1 →
      let s := runParClean D M_init c_init L N H
      0 < s.2.2.2.1 ∧
      s.2.2.2.2 ≤ 2 * T * (N - 1) ∧
      st.IsValidState N Λ₀ (seqSetState ∅ H) s.2.1 s.2.2.1 := by
    intro H hHval hHops
    obtain ⟨hvs, hdf, happ, hrem_le, hlen, hm, hc, hp, hcl_lb, hclean⟩ :=
      runParClean_inv D M_init c_init L N H hHval (by omega)
    set s := runParClean D M_init c_init L N H
    let padN : ℕ := N - s.1.length
    let dummy : Fin (2 ^ u) := ⟨0, by positivity⟩
    let pad : List (Op u) := List.replicate padN (Op.lookup dummy)
    let seq : List (Op u) := s.1 ++ pad
    have hcard_end : (seqSetState ∅ H).card ≤ N := by
      have := par_card_seqSetState_le ∅ H
      simp only [Finset.card_empty, zero_add] at this
      omega
    have hseq_len_lo : N ≤ seq.length := by
      simp only [seq, pad, List.length_append, List.length_replicate, padN]; omega
    have hseq_len_hi : seq.length ≤ 2 * N := by
      simp only [seq, pad, List.length_append, List.length_replicate, padN]; omega
    have hseq_vs : IsValidSeq N u seq := by
      refine ⟨fun h0 => by rw [h0] at hseq_len_lo; simp at hseq_len_lo; omega, ?_⟩
      rw [par_isValidSeqFrom_append, happ]
      exact ⟨hvs, par_isValidSeq_of_onlyLookups N _ pad (par_isOnlyLookups_replicate _ _) hcard_end⟩
    have hseq_df : IsDeleteFreeDistinct seq := by
      unfold IsDeleteFreeDistinct
      rw [par_isDeleteFreeFrom_append, happ]
      exact ⟨hdf, par_isDeleteFree_of_onlyLookups _ pad (par_isOnlyLookups_replicate _ _)⟩
    have hexec := hAll seq hseq_vs hseq_df hseq_len_lo hseq_len_hi
    have hprobes_le_seq : s.2.2.2.2 ≤ T * seq.length := by
      have h1 : s.2.2.2.2 ≤ (execParIOSeqFrom D M_init c_init ∅ seq).2.2.2.2 := by
        dsimp only [seq]; rw [execParIOSeqFrom_append]
        have hp' : (execParIOSeqFrom D M_init c_init ∅ s.1).2.2.2.2 = s.2.2.2.2 := hp
        dsimp only; rw [hp']; omega
      have h2R : ((execParIOSeqFrom D M_init c_init ∅ seq).2.2.2.2 : ℝ) ≤ (T : ℝ) * (seq.length : ℝ) :=
        hexec.2
      have h2 : (execParIOSeqFrom D M_init c_init ∅ seq).2.2.2.2 ≤ T * seq.length := by
        exact_mod_cast h2R
      omega
    have hlkps_lt : N - s.2.2.2.1 ≤ N - 1 := by
      by_contra hge
      have hlkps_eq : N - s.2.2.2.1 = N := by omega
      have hs_len_ge : N ≤ s.1.length := by omega
      have hpad0 : padN = 0 := by omega
      have hseq_len : seq.length = s.1.length := by
        simp [seq, pad, hpad0]
      have hs_le_2N : s.1.length ≤ 2 * N - 1 := by omega
      have h1 : (2 * T + 1) * N ≤ s.2.2.2.2 := by
        have hcl' : (2 * T + 1) * (N - s.2.2.2.1) ≤ s.2.2.2.2 := hcl_lb
        rwa [hlkps_eq] at hcl'
      have h2 : s.2.2.2.2 ≤ T * (2 * N - 1) := by
        have : T * seq.length ≤ T * (2 * N - 1) := Nat.mul_le_mul_left T (by omega)
        omega
      have h3 : T * (2 * N - 1) < (2 * T + 1) * N := by
        have h2N : 2 * N - 1 ≤ 2 * N := by omega
        have ha : T * (2 * N - 1) ≤ T * (2 * N) := Nat.mul_le_mul_left T h2N
        have hb : T * (2 * N) = 2 * T * N := by ring
        have hc : (2 * T + 1) * N = 2 * T * N + N := by ring
        omega
      omega
    have hrem_pos : 0 < s.2.2.2.1 := by omega
    have hprobes_bound : s.2.2.2.2 ≤ 2 * T * (N - 1) := by
      by_cases hlenN : s.1.length ≤ N
      · have hseq_eq : seq.length = N := by
          simp only [seq, pad, List.length_append, List.length_replicate, padN]; omega
        have h1 : s.2.2.2.2 ≤ T * N := by rwa [hseq_eq] at hprobes_le_seq
        have h2 : N ≤ 2 * (N - 1) := by omega
        have h3 : T * N ≤ T * (2 * (N - 1)) := Nat.mul_le_mul_left T h2
        have h4 : T * (2 * (N - 1)) = 2 * T * (N - 1) := by ring
        omega
      · have hpad0 : padN = 0 := by omega
        have hseq_eq : seq.length = totalOps H + (N - s.2.2.2.1) := by
          simp only [seq, pad, hpad0, List.length_append, List.length_replicate, add_zero, hlen]
        set c := N - s.2.2.2.1
        have htot_le : s.2.2.2.2 ≤ T * (N - 1 + c) := by
          have : T * seq.length ≤ T * (N - 1 + c) :=
            Nat.mul_le_mul_left T (by omega)
          omega
        have hcl' : (2 * T + 1) * c ≤ s.2.2.2.2 := hcl_lb
        have hmul1 : (2 * T + 1) * c = 2 * (T * c) + c := by ring
        have hmul2 : T * (N - 1 + c) = T * (N - 1) + T * c := by ring
        have h2T : 2 * T * (N - 1) = 2 * (T * (N - 1)) := by ring
        have hstep : T * c ≤ T * (N - 1) := by omega
        omega
    have hvalid_end : IsParIODeltaValid D δ s.2.1 s.2.2.1 (seqSetState ∅ H) := by
      have hpre := allStepsParIODeltaValidFrom_prefix D δ M_init c_init ∅ s.1 pad hexec.1
      dsimp only at hpre
      rw [hm, hc, par_execParIOSeqFrom_set, happ] at hpre
      exact hpre
    have heval : ∀ x : Fin (2 ^ u),
        (st.rtree s.2.2.1 x).eval s.2.1 = (execParIOTree s.2.1 (D.tree s.2.2.1 (.lookup x))).2.2.1 :=
      fun x => extractTruncParROTree_eval_empty_of_le s.2.1 L _ (hclean hrem_pos x)
    have hro := par_roTree_amq_valid_of_isDeltaValid (δ := δ) (by omega) hcard_end hvalid_end heval
    refine ⟨hrem_pos, hprobes_bound, ?_, ?_⟩
    · intro x hx; exact hro.1 x (Finset.mem_inter.mp hx).1
    · exact hro.2
  let s0 := runParClean D M_init c_init L N []
  have hs0 := hCleanGood [] trivial (by simp [totalOps])
  let M₀ : Mem bCell (C * N) := s0.2.1
  let v₀ : Fin st.numCache := s0.2.2.1
  let P : ParOnlinePlayer st ∅ (N - 1) M₀ v₀ := {
    step := fun H_pref _ bt =>
      let s := runParClean D M_init c_init L N (H_pref ++ [bt])
      (s.2.1, s.2.2.1)
  }
  have hP_track : ∀ H : List (Batch u),
      let s := runParClean D M_init c_init L N H
      P.memOf H = s.2.1 ∧
      P.cacheOf H = s.2.2.1 ∧
      P.totalCost H ≤ s.2.2.2.2 - s0.2.2.2.2 := by
    intro H
    induction H using List.reverseRecOn with
    | nil =>
        refine ⟨rfl, rfl, by simp [ParOnlinePlayer.totalCost_nil]⟩
    | append_singleton H bt ih =>
        obtain ⟨hmem_H, hcache_H, hcost_H⟩ := ih
        have hmem_s : P.memOf (H ++ [bt]) = (runParClean D M_init c_init L N (H ++ [bt])).2.1 := by
          simp only [ParOnlinePlayer.memOf, ParOnlinePlayer.run_snoc, P]
        have hcache_s : P.cacheOf (H ++ [bt]) = (runParClean D M_init c_init L N (H ++ [bt])).2.2.1 := by
          simp only [ParOnlinePlayer.cacheOf, ParOnlinePlayer.run_snoc, P]
        have hstep_hd :
            Internal.hammingDist (runParClean D M_init c_init L N H).2.1
              (runParClean D M_init c_init L N (H ++ [bt])).2.1 ≤
              (applyParCleanBatch D L (runParClean D M_init c_init L N H).2.1
                (runParClean D M_init c_init L N H).2.2.1
                (runParClean D M_init c_init L N H).2.2.2.1 bt).2.2.2.2 := by
          rw [runParClean_snoc]
          set s := runParClean D M_init c_init L N H
          set rB := execParIOSeqFrom D s.2.1 s.2.2.1 ∅ (batchOps bt)
          set rC := parCleanLoop D L s.2.2.2.1 rB.1 rB.2.1
          have hrc := parCleanLoop_spec D L s.2.2.2.1 rB.1 rB.2.1 ∅
          have h1 : Internal.hammingDist s.2.1 rB.1 ≤ rB.2.2.2.2 := by
            have hhd_le : ∀ (M : Mem bCell (C * N)) (c : Fin (2 ^ M_ram)) (X : Finset (Fin (2 ^ u)))
                (ops : List (Op u)),
                Internal.hammingDist M (execParIOSeqFrom D M c X ops).1 ≤
                  (execParIOSeqFrom D M c X ops).2.2.2.2 := by
              intro M c X ops
              induction ops generalizing M c X with
              | nil => simp [execParIOSeqFrom, Internal.hammingDist_self]
              | cons σ rest iho =>
                  dsimp only [execParIOSeqFrom]
                  have ha := hammingDist_execParIOTree_le M (D.tree c σ)
                  have hb := iho (execParIOTree M (D.tree c σ)).1
                    (execParIOTree M (D.tree c σ)).2.1 (applyOp X σ)
                  have htri := Internal.hammingDist_triangle M (execParIOTree M (D.tree c σ)).1
                    (execParIOSeqFrom D (execParIOTree M (D.tree c σ)).1
                      (execParIOTree M (D.tree c σ)).2.1 (applyOp X σ) rest).1
                  omega
            exact hhd_le s.2.1 s.2.2.1 ∅ (batchOps bt)
          have h2 : Internal.hammingDist rB.1 rC.2.1 ≤ rC.2.2.2.2 := by
            have hhd_le : ∀ (M : Mem bCell (C * N)) (c : Fin (2 ^ M_ram)) (X : Finset (Fin (2 ^ u)))
                (ops : List (Op u)),
                Internal.hammingDist M (execParIOSeqFrom D M c X ops).1 ≤
                  (execParIOSeqFrom D M c X ops).2.2.2.2 := by
              intro M c X ops
              induction ops generalizing M c X with
              | nil => simp [execParIOSeqFrom, Internal.hammingDist_self]
              | cons σ rest iho =>
                  dsimp only [execParIOSeqFrom]
                  have ha := hammingDist_execParIOTree_le M (D.tree c σ)
                  have hb := iho (execParIOTree M (D.tree c σ)).1
                    (execParIOTree M (D.tree c σ)).2.1 (applyOp X σ)
                  have htri := Internal.hammingDist_triangle M (execParIOTree M (D.tree c σ)).1
                    (execParIOSeqFrom D (execParIOTree M (D.tree c σ)).1
                      (execParIOTree M (D.tree c σ)).2.1 (applyOp X σ) rest).1
                  omega
            rw [← hrc.2.2.1, ← hrc.2.2.2.2.2.1]
            exact hhd_le rB.1 rB.2.1 ∅ rC.1
          have htri := Internal.hammingDist_triangle s.2.1 rB.1 rC.2.1
          change Internal.hammingDist s.2.1 rC.2.1 ≤ rB.2.2.2.2 + rC.2.2.2.2
          omega
        have hmono0 : s0.2.2.2.2 ≤ (runParClean D M_init c_init L N H).2.2.2.2 := by
          clear hcost_H hmem_H hcache_H hmem_s hcache_s hstep_hd bt
          induction H using List.reverseRecOn with
          | nil => exact le_rfl
          | append_singleton H' bt' ih' =>
              rw [runParClean_snoc]
              exact Nat.le_trans ih' (Nat.le_add_right _ _)
        refine ⟨hmem_s, hcache_s, ?_⟩
        rw [P.totalCost_snoc, hmem_H, hmem_s]
        have hsnoc_p : (runParClean D M_init c_init L N (H ++ [bt])).2.2.2.2 =
            (runParClean D M_init c_init L N H).2.2.2.2 +
              (applyParCleanBatch D L (runParClean D M_init c_init L N H).2.1
                (runParClean D M_init c_init L N H).2.2.1
                (runParClean D M_init c_init L N H).2.2.2.1 bt).2.2.2.2 := by
          rw [runParClean_snoc]
        omega
  have hN'lo : (N : ℝ) / (β : ℝ) ^ (1 : ℕ) ≤ ((N - 1 : ℕ) : ℝ) := by
    rw [pow_one, div_le_iff₀ (by positivity)]
    have hnat : N ≤ (N - 1) * β :=
      le_trans (show N ≤ (N - 1) * 2 by omega) (Nat.mul_le_mul_left _ (by omega))
    exact_mod_cast hnat
  obtain ⟨H, hHval, _hHlen, hHwin⟩ :=
    par_inductive_depth_lower_bound ws (C := C) (kC := 0) (T' := 2 * T)
      (a := 0) (b := 1) (c := 0) (lam := 0) (β := β) (Λ₀ := Λ₀)
      hN hC (by omega) hβ1 hw24 hbCell_le hlogS_le hβwEff hβT hΛ₀ hβN
      (by simpa [Nat.zero_add, parDepthExp, Λ₀] using hβU)
      st (N - 1) Λ₀ (by omega) hN'lo (by omega)
      (by simp) le_rfl hMram hΛ₀ (by simp) (by simp) ∅ (by simp) M₀ v₀ hs0.2.2 P
  rcases hHwin with ⟨i, hi1, hi2, hnv⟩ | hcost_gt
  · have htake_val := par_isValidBatchSeqFrom_take Finset.univ ∅ H hHval.2.2 i
    have htake_ops := le_trans (par_totalOps_take_le H i) hHval.2.1
    have hgood_i := hCleanGood (H.take i) htake_val htake_ops
    obtain ⟨hmem_i, hcache_i, _⟩ := hP_track (H.take i)
    rw [hmem_i, hcache_i] at hnv
    exact hnv hgood_i.2.2
  · have hgood_H := hCleanGood H hHval.2.2 hHval.2.1
    have hcost_H := (hP_track H).2.2
    omega

/-- **Proposition 10.1(3) (`K = 1`, `HasIOReadRounds k` specialization):** `ws = List.replicate k (2 * T)`. -/
theorem par_symmetric_amortized_lower_bound_rounds
    (N u bCell wEff C k T β M_ram : ℕ) (δ : ℝ)
    (hN : 16 ≤ N) (hC : 1 ≤ C) (hT : 1 ≤ T) (hδ : 0 ≤ δ) (hβ1 : 1000000 ≤ β)
    (hw24 : 24 ≤ wEff) (hbCell_le : bCell ≤ wEff)
    (hlogS_le : 2 * Nat.clog 2 (C * N + 1) ≤ wEff) (hβwEff : wEff ≤ β)
    (hβT : 1000000 * 21 ^ (List.replicate k (2 * T)).sum * (2 * T) ≤ β)
    (hMram : (M_ram : ℝ) ≤ (N : ℝ) / (β : ℝ) ^ parDExp (List.replicate k (2 * T)))
    (hβN : β ^ parDepthExp (List.replicate k (2 * T)) ≤ N)
    (hβU : (N : ℝ) * (C : ℝ) ^ (List.replicate k (2 * T)).sum * (1 + δ * (2 : ℝ) ^ u / (N : ℝ)) *
      (β : ℝ) ^ parDepthExp (List.replicate k (2 * T)) ≤ (2 : ℝ) ^ u)
    (D : ParMembershipStructure u bCell (C * N) M_ram)
    (hRounds : ∀ (c : Fin (2 ^ M_ram)) (x : Fin (2 ^ u)), (D.tree c (.lookup x)).HasIOReadRounds k)
    (M_init : Mem bCell (C * N)) (c_init : Fin (2 ^ M_ram)) :
    ∃ seq : List (Op u),
      IsValidSeq N u seq ∧ IsDeleteFreeDistinct seq ∧ N ≤ seq.length ∧ seq.length ≤ 2 * N ∧
      ¬ CorrectlyExecutesParIODeltaAMQWithinAmortizedFrom D M_init c_init δ seq (T : ℝ) :=
  par_symmetric_amortized_lower_bound N u bCell wEff C T β M_ram (List.replicate k (2 * T)) δ
    hN hC hT hδ hβ1 hw24 hbCell_le hlogS_le hβwEff hβT hMram hβN hβU D
    (fun c x => extractTruncParROTree_roundWidths_replicate _ _ (hRounds c x)) M_init c_init

/-- **Proposition 10.1(3) (`K = 1`, 1-round-adaptive `[c₁, 2 * T]` specialization):** -/
theorem par_symmetric_amortized_lower_bound_oneAdaptive
    (N u bCell wEff C c₁ T β M_ram : ℕ) (δ : ℝ)
    (hN : 16 ≤ N) (hC : 1 ≤ C) (hT : 1 ≤ T) (hδ : 0 ≤ δ) (hβ1 : 1000000 ≤ β)
    (hw24 : 24 ≤ wEff) (hbCell_le : bCell ≤ wEff)
    (hlogS_le : 2 * Nat.clog 2 (C * N + 1) ≤ wEff) (hβwEff : wEff ≤ β)
    (hβT : 1000000 * 21 ^ ([c₁, 2 * T]).sum * (2 * T) ≤ β)
    (hMram : (M_ram : ℝ) ≤ (N : ℝ) / (β : ℝ) ^ parDExp [c₁, 2 * T])
    (hβN : β ^ parDepthExp [c₁, 2 * T] ≤ N)
    (hβU : (N : ℝ) * (C : ℝ) ^ ([c₁, 2 * T]).sum * (1 + δ * (2 : ℝ) ^ u / (N : ℝ)) *
      (β : ℝ) ^ parDepthExp [c₁, 2 * T] ≤ (2 : ℝ) ^ u)
    (D : ParMembershipStructure u bCell (C * N) M_ram)
    (hRounds : ∀ (c : Fin (2 ^ M_ram)) (x : Fin (2 ^ u)), (D.tree c (.lookup x)).HasIOReadRounds 2)
    (hWidth1 : ∀ (c : Fin (2 ^ M_ram)) (x : Fin (2 ^ u)),
      (D.tree c (.lookup x)).HasIORound1WidthAtMost c₁)
    (M_init : Mem bCell (C * N)) (c_init : Fin (2 ^ M_ram)) :
    ∃ seq : List (Op u),
      IsValidSeq N u seq ∧ IsDeleteFreeDistinct seq ∧ N ≤ seq.length ∧ seq.length ≤ 2 * N ∧
      ¬ CorrectlyExecutesParIODeltaAMQWithinAmortizedFrom D M_init c_init δ seq (T : ℝ) :=
  par_symmetric_amortized_lower_bound N u bCell wEff C T β M_ram [c₁, 2 * T] δ
    hN hC hT hδ hβ1 hw24 hbCell_le hlogS_le hβwEff hβT hMram hβN hβU D
    (fun c x => extractTruncParROTree_roundWidths_oneAdaptive le_rfl _ _ (hRounds c x) (hWidth1 c x))
    M_init c_init

/-! ## 4. Proposition 10.1(3): `K`-Bank `CleanKill` Ensemble Amortized Driver -/

private structure ParCKState (u bCell S M_ram K : ℕ) where
  mem : Fin K → Mem bCell S
  ram : Fin K → Fin (2 ^ M_ram)
  probes : Fin K → ℕ
  alive : Fin K → Bool
  X : Finset (Fin (2 ^ u))
  log : List (Op u)

private noncomputable def parCKInit {u bCell S M_ram K : ℕ}
    (D : Fin K → ParMembershipStructure u bCell S M_ram)
    (M_init : Fin K → Mem bCell S) (c_init : Fin K → Fin (2 ^ M_ram)) (δ : ℝ) :
    ParCKState u bCell S M_ram K where
  mem := M_init
  ram := c_init
  probes := fun _ => 0
  alive := fun i => decide (IsParIODeltaValid (D i) δ (M_init i) (c_init i) ∅)
  X := ∅
  log := []

private noncomputable def parCKStepOp {u bCell S M_ram K : ℕ}
    (D : Fin K → ParMembershipStructure u bCell S M_ram) (δ : ℝ) (B_p : ℕ)
    (st : ParCKState u bCell S M_ram K) (σ : Op u) : ParCKState u bCell S M_ram K :=
  { mem := fun j =>
      if st.alive j then
        if st.probes j + (execParIOTree (st.mem j) ((D j).tree (st.ram j) σ)).2.2.2 ≤ B_p ∧
            IsParIODeltaValid (D j) δ (execParIOTree (st.mem j) ((D j).tree (st.ram j) σ)).1
              (execParIOTree (st.mem j) ((D j).tree (st.ram j) σ)).2.1 (applyOp st.X σ) then
          (execParIOTree (st.mem j) ((D j).tree (st.ram j) σ)).1
        else st.mem j
      else st.mem j
    ram := fun j =>
      if st.alive j then
        if st.probes j + (execParIOTree (st.mem j) ((D j).tree (st.ram j) σ)).2.2.2 ≤ B_p ∧
            IsParIODeltaValid (D j) δ (execParIOTree (st.mem j) ((D j).tree (st.ram j) σ)).1
              (execParIOTree (st.mem j) ((D j).tree (st.ram j) σ)).2.1 (applyOp st.X σ) then
          (execParIOTree (st.mem j) ((D j).tree (st.ram j) σ)).2.1
        else st.ram j
      else st.ram j
    probes := fun j =>
      if st.alive j then
        if st.probes j + (execParIOTree (st.mem j) ((D j).tree (st.ram j) σ)).2.2.2 ≤ B_p ∧
            IsParIODeltaValid (D j) δ (execParIOTree (st.mem j) ((D j).tree (st.ram j) σ)).1
              (execParIOTree (st.mem j) ((D j).tree (st.ram j) σ)).2.1 (applyOp st.X σ) then
          st.probes j + (execParIOTree (st.mem j) ((D j).tree (st.ram j) σ)).2.2.2
        else st.probes j
      else st.probes j
    alive := fun j =>
      if st.alive j then
        decide (st.probes j + (execParIOTree (st.mem j) ((D j).tree (st.ram j) σ)).2.2.2 ≤ B_p ∧
          IsParIODeltaValid (D j) δ (execParIOTree (st.mem j) ((D j).tree (st.ram j) σ)).1
            (execParIOTree (st.mem j) ((D j).tree (st.ram j) σ)).2.1 (applyOp st.X σ))
      else false
    X := applyOp st.X σ
    log := st.log ++ [σ] }

private def parCKPot {u bCell S M_ram K : ℕ} (L : ℕ) (st : ParCKState u bCell S M_ram K) : ℕ :=
  ∑ j : Fin K, (st.probes j / (L + 1) + if st.alive j then 0 else 1)

private noncomputable def findParCKSlow {u bCell S M_ram K : ℕ}
    (D : Fin K → ParMembershipStructure u bCell S M_ram) (L : ℕ)
    (st : ParCKState u bCell S M_ram K) : Option (Fin K × Fin (2 ^ u)) :=
  if h : ∃ p : Fin K × Fin (2 ^ u),
      st.alive p.1 = true ∧ L < (execParIOTree (st.mem p.1) ((D p.1).tree (st.ram p.1) (.lookup p.2))).2.2.2 then
    some (Classical.choose h)
  else none

private lemma findParCKSlow_none_iff {u bCell S M_ram K : ℕ}
    (D : Fin K → ParMembershipStructure u bCell S M_ram) (L : ℕ)
    (st : ParCKState u bCell S M_ram K) :
    findParCKSlow D L st = none ↔
      ∀ (j : Fin K), st.alive j = true →
        ∀ x : Fin (2 ^ u), (execParIOTree (st.mem j) ((D j).tree (st.ram j) (.lookup x))).2.2.2 ≤ L := by
  unfold findParCKSlow
  split_ifs with h
  · constructor
    · intro h0; cases h0
    · intro hall; rcases h with ⟨⟨j, x⟩, ha, hlt⟩; dsimp only at ha hlt; have := hall j ha x; omega
  · simp only [true_iff]
    intro j ha x
    by_contra hlt; push Not at hlt; exact h ⟨(j, x), ha, hlt⟩

private lemma findParCKSlow_some {u bCell S M_ram K : ℕ}
    (D : Fin K → ParMembershipStructure u bCell S M_ram) (L : ℕ)
    (st : ParCKState u bCell S M_ram K) {p : Fin K × Fin (2 ^ u)}
    (h : findParCKSlow D L st = some p) :
    st.alive p.1 = true ∧
      L < (execParIOTree (st.mem p.1) ((D p.1).tree (st.ram p.1) (.lookup p.2))).2.2.2 := by
  unfold findParCKSlow at h
  split_ifs at h with hex
  · cases h; exact Classical.choose_spec hex

private noncomputable def parCKCleanLoop {u bCell S M_ram K : ℕ}
    (D : Fin K → ParMembershipStructure u bCell S M_ram) (δ : ℝ) (B_p L : ℕ) :
    ℕ → ParCKState u bCell S M_ram K → ParCKState u bCell S M_ram K × ℕ
  | 0, st => (st, 0)
  | rem + 1, st =>
      match findParCKSlow D L st with
      | none => (st, rem + 1)
      | some p => parCKCleanLoop D δ B_p L rem (parCKStepOp D δ B_p st (.lookup p.2))

private noncomputable def parCKApplyBatch {u bCell S M_ram K : ℕ}
    (D : Fin K → ParMembershipStructure u bCell S M_ram) (δ : ℝ) (B_p L : ℕ)
    (st : ParCKState u bCell S M_ram K) (rem : ℕ) (b : Batch u) :
    ParCKState u bCell S M_ram K × ℕ :=
  let st1 := (batchOps b).foldl (parCKStepOp D δ B_p) st
  parCKCleanLoop D δ B_p L rem st1

private noncomputable def parCKRunAux {u bCell S M_ram K : ℕ}
    (D : Fin K → ParMembershipStructure u bCell S M_ram) (δ : ℝ) (B_p L : ℕ) :
    ParCKState u bCell S M_ram K → ℕ → List (Batch u) → ParCKState u bCell S M_ram K × ℕ
  | st, rem, [] => (st, rem)
  | st, rem, b :: rest =>
      let res := parCKApplyBatch D δ B_p L st rem b
      parCKRunAux D δ B_p L res.1 res.2 rest

private noncomputable def parCKRun {u bCell S M_ram K : ℕ}
    (D : Fin K → ParMembershipStructure u bCell S M_ram)
    (M_init : Fin K → Mem bCell S) (c_init : Fin K → Fin (2 ^ M_ram))
    (δ : ℝ) (B_p L N : ℕ) (H : List (Batch u)) : ParCKState u bCell S M_ram K × ℕ :=
  let r0 := parCKCleanLoop D δ B_p L N (parCKInit D M_init c_init δ)
  parCKRunAux D δ B_p L r0.1 r0.2 H

private lemma parCKRunAux_append {u bCell S M_ram K : ℕ}
    (D : Fin K → ParMembershipStructure u bCell S M_ram) (δ : ℝ) (B_p L : ℕ)
    (st : ParCKState u bCell S M_ram K) (rem : ℕ) (H₁ H₂ : List (Batch u)) :
    parCKRunAux D δ B_p L st rem (H₁ ++ H₂) =
      let r1 := parCKRunAux D δ B_p L st rem H₁
      parCKRunAux D δ B_p L r1.1 r1.2 H₂ := by
  induction H₁ generalizing st rem with
  | nil => rfl
  | cons b rest ih => exact ih _ _

private lemma parCKRun_snoc {u bCell S M_ram K : ℕ}
    (D : Fin K → ParMembershipStructure u bCell S M_ram)
    (M_init : Fin K → Mem bCell S) (c_init : Fin K → Fin (2 ^ M_ram))
    (δ : ℝ) (B_p L N : ℕ) (H : List (Batch u)) (b : Batch u) :
    parCKRun D M_init c_init δ B_p L N (H ++ [b]) =
      let r := parCKRun D M_init c_init δ B_p L N H
      parCKApplyBatch D δ B_p L r.1 r.2 b := by
  simp only [parCKRun, parCKRunAux_append, parCKRunAux]

private def ParCKBankInv {u bCell S M_ram K : ℕ}
    (D : Fin K → ParMembershipStructure u bCell S M_ram)
    (M_init : Fin K → Mem bCell S) (c_init : Fin K → Fin (2 ^ M_ram))
    (δ : ℝ) (B_p : ℕ) (st : ParCKState u bCell S M_ram K) : Prop :=
  applyOps ∅ st.log = st.X ∧
  ∀ j : Fin K,
    st.probes j ≤ B_p ∧
    (st.alive j = true →
      let r := execParIOSeqFrom (D j) (M_init j) (c_init j) ∅ st.log
      st.mem j = r.1 ∧ st.ram j = r.2.1 ∧ st.probes j = r.2.2.2.2 ∧
      allStepsParIODeltaValidFrom (D j) δ (M_init j) (c_init j) ∅ st.log) ∧
    (st.alive j = false →
      ¬ allStepsParIODeltaValidFrom (D j) δ (M_init j) (c_init j) ∅ st.log ∨
      B_p < (execParIOSeqFrom (D j) (M_init j) (c_init j) ∅ st.log).2.2.2.2)

private lemma parCKStepOp_preserves {u bCell S M_ram K : ℕ}
    (D : Fin K → ParMembershipStructure u bCell S M_ram)
    (M_init : Fin K → Mem bCell S) (c_init : Fin K → Fin (2 ^ M_ram))
    (δ : ℝ) (B_p L : ℕ) (st : ParCKState u bCell S M_ram K) (σ : Op u)
    (hinv : ParCKBankInv D M_init c_init δ B_p st) :
    let st' := parCKStepOp D δ B_p st σ
    ParCKBankInv D M_init c_init δ B_p st' ∧
    (∀ j : Fin K,
      st.probes j ≤ st'.probes j ∧
      Internal.hammingDist (st.mem j) (st'.mem j) ≤ st'.probes j - st.probes j ∧
      (st.probes j / (L + 1) + if st.alive j then 0 else 1) ≤
        (st'.probes j / (L + 1) + if st'.alive j then 0 else 1)) := by
  refine ⟨⟨?_, fun j => ?_⟩, fun j => ?_⟩
  · dsimp only [parCKStepOp]; rw [applyOps_append, hinv.1]; rfl
  · dsimp only [parCKStepOp]
    obtain ⟨hpr, hal, hdead⟩ := hinv.2 j
    by_cases ha : st.alive j = true
    · obtain ⟨hm, hc, hp, hall⟩ := hal ha
      have hseq_snoc :
          (execParIOSeqFrom (D j) (M_init j) (c_init j) ∅ (st.log ++ [σ])).1 =
            (execParIOTree (st.mem j) ((D j).tree (st.ram j) σ)).1 ∧
          (execParIOSeqFrom (D j) (M_init j) (c_init j) ∅ (st.log ++ [σ])).2.1 =
            (execParIOTree (st.mem j) ((D j).tree (st.ram j) σ)).2.1 ∧
          (execParIOSeqFrom (D j) (M_init j) (c_init j) ∅ (st.log ++ [σ])).2.2.2.2 =
            st.probes j + (execParIOTree (st.mem j) ((D j).tree (st.ram j) σ)).2.2.2 := by
        rw [execParIOSeqFrom_append, ← hm, ← hc, ← hp]; simp [execParIOSeqFrom]
      by_cases hok : st.probes j + (execParIOTree (st.mem j) ((D j).tree (st.ram j) σ)).2.2.2 ≤ B_p ∧
          IsParIODeltaValid (D j) δ (execParIOTree (st.mem j) ((D j).tree (st.ram j) σ)).1
            (execParIOTree (st.mem j) ((D j).tree (st.ram j) σ)).2.1 (applyOp st.X σ)
      · simp only [ha, hok, true_and, decide_true, ↓reduceIte]
        refine ⟨(fun _ => ⟨hseq_snoc.1.symm, hseq_snoc.2.1.symm, hseq_snoc.2.2.symm, ?_⟩),
          fun h => Bool.noConfusion h⟩
        rw [par_allSteps_append_iff]
        refine ⟨hall, ?_⟩
        dsimp only [allStepsParIODeltaValidFrom]
        have hXeq : (execParIOSeqFrom (D j) (M_init j) (c_init j) ∅ st.log).2.2.1 = st.X := by
          rw [par_execParIOSeqFrom_set, hinv.1]
        rw [← hm, ← hc, hXeq]
        have hpre_v := allStepsParIODeltaValidFrom_prefix (D j) δ (M_init j) (c_init j) ∅ st.log []
          (by simpa using hall)
        dsimp only at hpre_v
        rw [← hm, ← hc, hXeq] at hpre_v
        exact ⟨hpre_v, hok.2⟩
      · simp only [ha, hok, decide_false, ↓reduceIte]
        refine ⟨hpr, (fun h => Bool.noConfusion h), fun _ => ?_⟩
        rw [not_and_or] at hok
        rcases hok with hgt | hnv
        · right; rw [hseq_snoc.2.2]; omega
        · left
          intro hall'
          have hend := allStepsParIODeltaValidFrom_prefix (D j) δ (M_init j) (c_init j) ∅
            (st.log ++ [σ]) [] (by simpa using hall')
          dsimp only at hend
          rw [hseq_snoc.1, hseq_snoc.2.1, par_execParIOSeqFrom_set, applyOps_append, hinv.1] at hend
          exact hnv hend
    · have haf : st.alive j = false := Bool.eq_false_iff.mpr ha
      simp only [ha]
      refine ⟨hpr, (fun h => Bool.noConfusion h), fun _ => ?_⟩
      rcases hdead haf with hnv | hgt
      · left; intro hall'; exact hnv ((par_allSteps_append_iff _ _ _ _ _ _ _).mp hall').1
      · right; rw [execParIOSeqFrom_append]; dsimp only; omega
  · dsimp only [parCKStepOp]
    by_cases ha : st.alive j = true
    · by_cases hok : st.probes j + (execParIOTree (st.mem j) ((D j).tree (st.ram j) σ)).2.2.2 ≤ B_p ∧
          IsParIODeltaValid (D j) δ (execParIOTree (st.mem j) ((D j).tree (st.ram j) σ)).1
            (execParIOTree (st.mem j) ((D j).tree (st.ram j) σ)).2.1 (applyOp st.X σ)
      · simp only [ha, hok, true_and, decide_true, ↓reduceIte]
        refine ⟨Nat.le_add_right _ _, ?_, ?_⟩
        · rw [Nat.add_sub_cancel_left]; exact hammingDist_execParIOTree_le _ _
        · have hdiv : st.probes j / (L + 1) ≤
              (st.probes j + (execParIOTree (st.mem j) ((D j).tree (st.ram j) σ)).2.2.2) / (L + 1) :=
            Nat.div_le_div_right (Nat.le_add_right _ _)
          omega
      · simp only [ha, hok, decide_false, Bool.false_eq_true, ↓reduceIte]
        refine ⟨le_rfl, by simp [Internal.hammingDist_self], by omega⟩
    · simp only [ha, Bool.false_eq_true, ↓reduceIte]
      exact ⟨le_rfl, by simp [Internal.hammingDist_self], le_rfl⟩

private lemma parCKStepOp_slow_pot {u bCell S M_ram K : ℕ}
    (D : Fin K → ParMembershipStructure u bCell S M_ram)
    (M_init : Fin K → Mem bCell S) (c_init : Fin K → Fin (2 ^ M_ram))
    (δ : ℝ) (B_p L : ℕ) (st : ParCKState u bCell S M_ram K)
    (i : Fin K) (x : Fin (2 ^ u))
    (hinv : ParCKBankInv D M_init c_init δ B_p st)
    (hal : st.alive i = true)
    (hslow : L < (execParIOTree (st.mem i) ((D i).tree (st.ram i) (.lookup x))).2.2.2) :
    parCKPot L st + 1 ≤ parCKPot L (parCKStepOp D δ B_p st (.lookup x)) := by
  have hmono := (parCKStepOp_preserves D M_init c_init δ B_p L st (.lookup x) hinv).2
  set st' := parCKStepOp D δ B_p st (.lookup x)
  have hi_strict :
      (st.probes i / (L + 1) + if st.alive i then 0 else 1) + 1 ≤
        (st'.probes i / (L + 1) + if st'.alive i then 0 else 1) := by
    dsimp only [st', parCKStepOp]
    by_cases hok : st.probes i + (execParIOTree (st.mem i) ((D i).tree (st.ram i) (.lookup x))).2.2.2 ≤ B_p ∧
        IsParIODeltaValid (D i) δ (execParIOTree (st.mem i) ((D i).tree (st.ram i) (.lookup x))).1
          (execParIOTree (st.mem i) ((D i).tree (st.ram i) (.lookup x))).2.1 (applyOp st.X (.lookup x))
    · simp only [hal, hok, true_and, decide_true, ↓reduceIte]
      have hdiv : st.probes i / (L + 1) + 1 ≤
          (st.probes i + (execParIOTree (st.mem i) ((D i).tree (st.ram i) (.lookup x))).2.2.2) / (L + 1) := by
        have h1 : st.probes i + (L + 1) ≤
            st.probes i + (execParIOTree (st.mem i) ((D i).tree (st.ram i) (.lookup x))).2.2.2 := by omega
        have h2 := Nat.div_le_div_right (c := L + 1) h1
        rw [Nat.add_div_right _ (Nat.succ_pos L)] at h2
        exact h2
      omega
    · simp only [hal, hok, decide_false, Bool.false_eq_true, ↓reduceIte]
      omega
  unfold parCKPot
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hrest := Finset.sum_le_sum (s := Finset.univ.erase i) fun j _ => (hmono j).2.2
  omega

private lemma parCKCleanLoop_spec {u bCell S M_ram K : ℕ}
    (D : Fin K → ParMembershipStructure u bCell S M_ram)
    (M_init : Fin K → Mem bCell S) (c_init : Fin K → Fin (2 ^ M_ram))
    (δ : ℝ) (B_p L : ℕ) (rem : ℕ) (st : ParCKState u bCell S M_ram K)
    (hinv : ParCKBankInv D M_init c_init δ B_p st) :
    let res := parCKCleanLoop D δ B_p L rem st
    ParCKBankInv D M_init c_init δ B_p res.1 ∧
    res.1.X = st.X ∧
    (∃ lkp : List (Op u), IsOnlyLookups lkp ∧ res.1.log = st.log ++ lkp ∧
      res.2 + lkp.length = rem ∧ parCKPot L st + lkp.length ≤ parCKPot L res.1) ∧
    (∀ j : Fin K,
      st.probes j ≤ res.1.probes j ∧
      Internal.hammingDist (st.mem j) (res.1.mem j) ≤ res.1.probes j - st.probes j) ∧
    (0 < res.2 →
      ∀ j : Fin K, res.1.alive j = true →
        ∀ x : Fin (2 ^ u), (execParIOTree (res.1.mem j) ((D j).tree (res.1.ram j) (.lookup x))).2.2.2 ≤ L) := by
  induction rem generalizing st with
  | zero =>
      refine ⟨hinv, rfl, ⟨[], trivial, by simp [parCKCleanLoop], by simp [parCKCleanLoop], by simp [parCKCleanLoop]⟩,
        fun j => ⟨le_rfl, by simp [parCKCleanLoop, Internal.hammingDist_self]⟩, fun h => by simp [parCKCleanLoop] at h⟩
  | succ rem ih =>
      simp only [parCKCleanLoop]
      cases hfind : findParCKSlow D L st with
      | none =>
          refine ⟨hinv, rfl, ⟨[], trivial, by simp, by simp, by simp⟩,
            fun j => ⟨le_rfl, by simp [Internal.hammingDist_self]⟩,
            fun _ => (findParCKSlow_none_iff D L st).mp hfind⟩
      | some p =>
          dsimp only
          obtain ⟨hal, hslow⟩ := findParCKSlow_some D L st hfind
          obtain ⟨hinv1, hstep1⟩ := parCKStepOp_preserves D M_init c_init δ B_p L st (.lookup p.2) hinv
          have hpot1 := parCKStepOp_slow_pot D M_init c_init δ B_p L st p.1 p.2 hinv hal hslow
          obtain ⟨hinv2, hX2, ⟨lkp, hol, hlog2, hrem2, hpot2⟩, hpr2, hclean2⟩ :=
            ih (parCKStepOp D δ B_p st (.lookup p.2)) hinv1
          refine ⟨hinv2, hX2, ⟨Op.lookup p.2 :: lkp, hol, ?_, ?_, ?_⟩, fun j => ?_, hclean2⟩
          · rw [hlog2]; simp [parCKStepOp]
          · simp only [List.length_cons]; omega
          · simp only [List.length_cons]; omega
          · obtain ⟨hp1, hd1, _⟩ := hstep1 j
            obtain ⟨hp2, hd2⟩ := hpr2 j
            have htri := Internal.hammingDist_triangle (st.mem j)
              ((parCKStepOp D δ B_p st (.lookup p.2)).mem j)
              ((parCKCleanLoop D δ B_p L rem (parCKStepOp D δ B_p st (.lookup p.2))).1.mem j)
            exact ⟨le_trans hp1 hp2, by omega⟩

private lemma parCKFoldl_batchOps_spec {u bCell S M_ram K : ℕ}
    (D : Fin K → ParMembershipStructure u bCell S M_ram)
    (M_init : Fin K → Mem bCell S) (c_init : Fin K → Fin (2 ^ M_ram))
    (δ : ℝ) (B_p L : ℕ) (st : ParCKState u bCell S M_ram K) (ops : List (Op u))
    (hinv : ParCKBankInv D M_init c_init δ B_p st) :
    let st' := ops.foldl (parCKStepOp D δ B_p) st
    ParCKBankInv D M_init c_init δ B_p st' ∧
    st'.X = applyOps st.X ops ∧
    st'.log = st.log ++ ops ∧
    parCKPot L st ≤ parCKPot L st' ∧
    (∀ j : Fin K,
      st.probes j ≤ st'.probes j ∧
      Internal.hammingDist (st.mem j) (st'.mem j) ≤ st'.probes j - st.probes j) := by
  induction ops generalizing st with
  | nil =>
      refine ⟨hinv, rfl, by simp, le_rfl, fun j => ⟨le_rfl, by simp [Internal.hammingDist_self]⟩⟩
  | cons σ rest ih =>
      obtain ⟨hinv1, hstep1⟩ := parCKStepOp_preserves D M_init c_init δ B_p L st σ hinv
      obtain ⟨hinv2, hX2, hlog2, hpot2, hpr2⟩ := ih (parCKStepOp D δ B_p st σ) hinv1
      have hpot1 : parCKPot L st ≤ parCKPot L (parCKStepOp D δ B_p st σ) :=
        Finset.sum_le_sum fun j _ => (hstep1 j).2.2
      refine ⟨hinv2, hX2, ?_, le_trans hpot1 hpot2, fun j => ?_⟩
      · simp only [List.foldl_cons]; rw [hlog2]; simp [parCKStepOp]
      · simp only [List.foldl_cons]
        obtain ⟨hp1, hd1, _⟩ := hstep1 j
        obtain ⟨hp2, hd2⟩ := hpr2 j
        have htri := Internal.hammingDist_triangle (st.mem j) ((parCKStepOp D δ B_p st σ).mem j)
          ((rest.foldl (parCKStepOp D δ B_p) (parCKStepOp D δ B_p st σ)).mem j)
        exact ⟨le_trans hp1 hp2, by omega⟩

private lemma parCKRun_inv {u bCell S M_ram K : ℕ}
    (D : Fin K → ParMembershipStructure u bCell S M_ram)
    (M_init : Fin K → Mem bCell S) (c_init : Fin K → Fin (2 ^ M_ram))
    (δ : ℝ) (B_p L N : ℕ) (H : List (Batch u))
    (hHval : IsValidBatchSeqFrom Finset.univ ∅ H) (hHops : totalOps H ≤ N) :
    let res := parCKRun D M_init c_init δ B_p L N H
    ParCKBankInv D M_init c_init δ B_p res.1 ∧
    IsValidSeqFrom N ∅ res.1.log ∧
    IsDeleteFreeDistinct res.1.log ∧
    res.1.X = seqSetState ∅ H ∧
    res.2 ≤ N ∧
    res.1.log.length = totalOps H + (N - res.2) ∧
    N - res.2 ≤ parCKPot L res.1 ∧
    (0 < res.2 →
      ∀ j : Fin K, res.1.alive j = true →
        ∀ x : Fin (2 ^ u), (execParIOTree (res.1.mem j) ((D j).tree (res.1.ram j) (.lookup x))).2.2.2 ≤ L) := by
  have hInitInv : ParCKBankInv D M_init c_init δ B_p (parCKInit D M_init c_init δ) := by
    refine ⟨rfl, fun j => ⟨Nat.zero_le _, fun ha => ?_, fun hf => ?_⟩⟩
    · refine ⟨rfl, rfl, rfl, ?_⟩
      exact of_decide_eq_true ha
    · left; exact of_decide_eq_false hf
  induction H using List.reverseRecOn with
  | nil =>
      obtain ⟨hinv, hX, ⟨lkp, hol, hlog, hrem, hpot⟩, _, hclean⟩ :=
        parCKCleanLoop_spec D M_init c_init δ B_p L N (parCKInit D M_init c_init δ) hInitInv
      dsimp only [parCKRun, parCKRunAux]
      have hlog' : (parCKCleanLoop D δ B_p L N (parCKInit D M_init c_init δ)).1.log = lkp := by
        simpa [parCKInit] using hlog
      refine ⟨hinv, ?_, ?_, hX, by omega, ?_, by omega, hclean⟩
      · rw [hlog']; exact par_isValidSeq_of_onlyLookups N ∅ lkp hol (by simp)
      · rw [hlog']; exact par_isDeleteFree_of_onlyLookups ∅ lkp hol
      · rw [hlog']; simp only [totalOps, List.map_nil, List.sum_nil, zero_add]; omega
  | append_singleton H bt ih =>
      have hHval_pre : IsValidBatchSeqFrom Finset.univ ∅ H := by
        simpa [List.take_left] using par_isValidBatchSeqFrom_take Finset.univ ∅ (H ++ [bt]) hHval H.length
      have hHops_pre : totalOps H ≤ N := by
        have : totalOps (H ++ [bt]) = totalOps H + bt.length := by simp [totalOps]
        omega
      obtain ⟨hinv, hvs, hdf, hX, hrem_le, hlen, hpot_le, _⟩ := ih hHval_pre hHops_pre
      have hbt_val : IsValidBatch Finset.univ (seqSetState ∅ H) bt :=
        ((IsValidBatchSeqFrom_append Finset.univ ∅ H [bt]).mp hHval).2.1
      rw [parCKRun_snoc]
      dsimp only
      set r := parCKRun D M_init c_init δ B_p L N H
      obtain ⟨hinv1, hX1, hlog1, hpot1, _⟩ :=
        parCKFoldl_batchOps_spec D M_init c_init δ B_p L r.1 (batchOps bt) hinv
      obtain ⟨hinv2, hX2, ⟨lkp, hol, hlog2, hrem2, hpot2⟩, _, hclean2⟩ :=
        parCKCleanLoop_spec D M_init c_init δ B_p L r.2 ((batchOps bt).foldl (parCKStepOp D δ B_p) r.1) hinv1
      have hcard_pre : (seqSetState ∅ H).card + bt.length ≤ N := by
        have h1 := par_card_seqSetState_le ∅ H
        have h2 : totalOps (H ++ [bt]) = totalOps H + bt.length := by simp [totalOps]
        simp only [Finset.card_empty, zero_add] at h1; omega
      have hcard_post : (applyBatch (seqSetState ∅ H) bt).card ≤ N := by
        have h1 : (applyBatch (seqSetState ∅ H) bt).card ≤ (seqSetState ∅ H).card + bt.length :=
          le_trans (Finset.card_union_le _ _) (Nat.add_le_add_left (List.toFinset_card_le bt) _)
        omega
      have hlog_eq : (parCKApplyBatch D δ B_p L r.1 r.2 bt).1.log = r.1.log ++ (batchOps bt ++ lkp) := by
        dsimp only [parCKApplyBatch]; rw [hlog2, hlog1, List.append_assoc]
      have hX_eq : (parCKApplyBatch D δ B_p L r.1 r.2 bt).1.X = seqSetState ∅ (H ++ [bt]) := by
        dsimp only [parCKApplyBatch]
        rw [hX2, hX1, hX, par_applyOps_batchOps, seqSetState_append]; rfl
      have hrem2' : (parCKApplyBatch D δ B_p L r.1 r.2 bt).2 + lkp.length = r.2 := hrem2
      have hpot2' : parCKPot L ((batchOps bt).foldl (parCKStepOp D δ B_p) r.1) + lkp.length ≤
          parCKPot L (parCKApplyBatch D δ B_p L r.1 r.2 bt).1 := hpot2
      refine ⟨hinv2, ?_, ?_, hX_eq, by omega, ?_, by omega, hclean2⟩
      · rw [hlog_eq]
        rw [par_isValidSeqFrom_append, par_isValidSeqFrom_append, hinv.1, hX, par_applyOps_batchOps]
        exact ⟨hvs, par_isValidSeq_batchOps N _ bt hcard_pre,
          par_isValidSeq_of_onlyLookups N _ lkp hol hcard_post⟩
      · rw [hlog_eq]; unfold IsDeleteFreeDistinct
        rw [par_isDeleteFreeFrom_append, par_isDeleteFreeFrom_append, hinv.1, hX, par_applyOps_batchOps]
        exact ⟨hdf, par_isDeleteFree_batchOps _ bt hbt_val.2.1 (fun x hx => (hbt_val.2.2 x hx).2),
          par_isDeleteFree_of_onlyLookups _ lkp hol⟩
      · rw [hlog_eq]
        have hbt_len : (batchOps bt).length = bt.length := by simp [batchOps]
        have htot : totalOps (H ++ [bt]) = totalOps H + bt.length := by simp [totalOps]
        simp only [List.length_append, hbt_len]
        omega

/-- **Proposition 10.1(3) (`K`-bank `CleanKill` ensemble amortized driver):**
For `1 ≤ K`, `4 * K ≤ N`, `T ≥ 1`, `L = 4 * K * T`, and any round profile `ws` covering
`(4 * K * T)`-truncated lookups of all `K` banks, there exists a single valid delete-free
distinct sequence `seq` (`N ≤ seq.length ≤ 2 * N`) on which **every** bank fails `δ`-AMQ
amortized execution within `T` external probes per operation. -/
theorem par_cleankill_ensemble_amortized_lower_bound
    (N u bCell wEff K C T β M_ram : ℕ) (ws : List ℕ) (δ : ℝ)
    (hN : 16 ≤ N)
    (hK : 1 ≤ K)
    (h4K : 4 * K ≤ N)
    (hC : 1 ≤ C)
    (hT : 1 ≤ T)
    (hδ : 0 ≤ δ)
    (hβ1 : 1000000 ≤ β)
    (hw24 : 24 ≤ wEff)
    (hbCell_le : bCell ≤ wEff)
    (hlogS_le : 2 * Nat.clog 2 ((K * C) * N + 1) ≤ wEff)
    (hβwEff : wEff ≤ β)
    (hβT : 1000000 * 21 ^ ws.sum * (4 * K * T) ≤ β)
    (hB_cat : ((Nat.clog 2 K + M_ram : ℕ) : ℝ) ≤ (N : ℝ) / (β : ℝ) ^ parDExp ws)
    (hβN : β ^ parDepthExp ws ≤ N)
    (hβU : (N : ℝ) * ((K * C : ℕ) : ℝ) ^ ws.sum * (1 + δ * (2 : ℝ) ^ u / (N : ℝ)) *
      (β : ℝ) ^ parDepthExp ws ≤ (2 : ℝ) ^ u)
    (D : Fin K → ParMembershipStructure u bCell (C * N) M_ram)
    (hWidths : ∀ (i : Fin K) (c : Fin (2 ^ M_ram)) (x : Fin (2 ^ u)),
      (extractTruncParROTree (4 * K * T) (fun _ => none) ((D i).tree c (.lookup x))).HasRoundWidths ws)
    (M_init : Fin K → Mem bCell (C * N)) (c_init : Fin K → Fin (2 ^ M_ram)) :
    ∃ seq : List (Op u),
      IsValidSeq N u seq ∧
      IsDeleteFreeDistinct seq ∧
      N ≤ seq.length ∧ seq.length ≤ 2 * N ∧
      ∀ i : Fin K, ¬ CorrectlyExecutesParIODeltaAMQWithinAmortizedFrom (D i) (M_init i) (c_init i) δ seq (T : ℝ) := by
  by_contra hAll
  push Not at hAll
  let L : ℕ := 4 * K * T
  let B_p : ℕ := 2 * T * N
  let Λ₀ : ℝ := 1 + δ * (2 : ℝ) ^ u / (N : ℝ)
  have hΛ₀ : 1 ≤ Λ₀ := by
    have : 0 ≤ δ * (2 : ℝ) ^ u / (N : ℝ) := by positivity
    linarith
  let st := mkParEnsembleCacheStruct hK ws (fun i c x =>
    extractTruncParROTree L (fun _ => none) ((D i).tree c (.lookup x)))
  have hPotBound : ∀ s : ParCKState u bCell (C * N) M_ram K,
      (∀ j : Fin K, s.probes j ≤ B_p) → parCKPot L s ≤ N - 1 := by
    intro s hpr
    have hq : B_p / (L + 1) ≤ (N - 1) / (2 * K) := by
      set q := (N - 1) / (2 * K)
      have hN_le : N ≤ 2 * K * (q + 1) := by
        have hlt : N - 1 < 2 * K * (q + 1) := by
          have hdm : 2 * K * q + (N - 1) % (2 * K) = N - 1 := Nat.div_add_mod (N - 1) (2 * K)
          have hmod : (N - 1) % (2 * K) < 2 * K := Nat.mod_lt (N - 1) (show 0 < 2 * K by omega)
          have hmul : 2 * K * (q + 1) = 2 * K * q + 2 * K := by ring
          omega
        omega
      have hlt_Bp : B_p < (q + 1) * (L + 1) := by
        have h1 : B_p ≤ 4 * K * T * (q + 1) := by
          calc B_p = 2 * T * N := rfl
            _ ≤ 2 * T * (2 * K * (q + 1)) := Nat.mul_le_mul_left _ hN_le
            _ = 4 * K * T * (q + 1) := by ring
        have h2 : 4 * K * T * (q + 1) < (q + 1) * (L + 1) := by
          have heq : (q + 1) * (L + 1) = 4 * K * T * (q + 1) + (q + 1) := by dsimp [L]; ring
          rw [heq]; exact Nat.lt_add_of_pos_right (Nat.succ_pos q)
        exact lt_of_le_of_lt h1 h2
      have hdiv_lt : B_p / (L + 1) < q + 1 := (Nat.div_lt_iff_lt_mul (Nat.succ_pos L)).mpr hlt_Bp
      omega
    have hsum : parCKPot L s ≤ K * ((N - 1) / (2 * K) + 1) := by
      unfold parCKPot
      calc ∑ j : Fin K, (s.probes j / (L + 1) + if s.alive j then 0 else 1)
          ≤ ∑ _j : Fin K, ((N - 1) / (2 * K) + 1) := by
            refine Finset.sum_le_sum fun j _ => ?_
            have hd := Nat.div_le_div_right (c := L + 1) (hpr j)
            split_ifs <;> omega
        _ = K * ((N - 1) / (2 * K) + 1) := by simp
    have hKmul : K * ((N - 1) / (2 * K)) ≤ (N - 1) / 2 := by
      have h1 : 2 * (K * ((N - 1) / (2 * K))) ≤ N - 1 := by
        calc 2 * (K * ((N - 1) / (2 * K))) = (2 * K) * ((N - 1) / (2 * K)) := by ring
          _ ≤ N - 1 := Nat.mul_div_le (N - 1) (2 * K)
      omega
    have hfin : K * ((N - 1) / (2 * K) + 1) ≤ N - 1 := by
      rw [Nat.mul_add, mul_one]; omega
    exact le_trans hsum hfin
  have hStepGood : ∀ H : List (Batch u),
      IsValidBatchSeqFrom Finset.univ ∅ H → totalOps H ≤ N - 1 →
      let res := parCKRun D M_init c_init δ B_p L N H
      0 < res.2 ∧
      ∃ i : Fin K, res.1.alive i = true ∧
        st.IsValidState N Λ₀ (seqSetState ∅ H)
          (concatMem res.1.mem) (finProdFinEquiv (i, res.1.ram i)) := by
    intro H hHval hHops
    obtain ⟨hinv, hvs, hdf, hX, hrem_le, hlen, hpot_le, hclean⟩ :=
      parCKRun_inv D M_init c_init δ B_p L N H hHval (by omega)
    set res := parCKRun D M_init c_init δ B_p L N H
    have hpot_ub : parCKPot L res.1 ≤ N - 1 := hPotBound res.1 (fun j => (hinv.2 j).1)
    have hrem_pos : 0 < res.2 := by omega
    let padN : ℕ := N - res.1.log.length
    let dummy : Fin (2 ^ u) := ⟨0, by positivity⟩
    let pad : List (Op u) := List.replicate padN (Op.lookup dummy)
    let seq : List (Op u) := res.1.log ++ pad
    have hcard_end : (seqSetState ∅ H).card ≤ N := by
      have := par_card_seqSetState_le ∅ H
      simp only [Finset.card_empty, zero_add] at this; omega
    have hseq_lo : N ≤ seq.length := by
      simp only [seq, pad, List.length_append, List.length_replicate, padN]; omega
    have hseq_hi : seq.length ≤ 2 * N := by
      simp only [seq, pad, List.length_append, List.length_replicate, padN]; omega
    have hseq_vs : IsValidSeq N u seq := by
      refine ⟨fun h0 => by rw [h0] at hseq_lo; simp at hseq_lo; omega, ?_⟩
      rw [par_isValidSeqFrom_append, hinv.1, hX]
      exact ⟨hvs, par_isValidSeq_of_onlyLookups N _ pad (par_isOnlyLookups_replicate _ _) hcard_end⟩
    have hseq_df : IsDeleteFreeDistinct seq := by
      unfold IsDeleteFreeDistinct
      rw [par_isDeleteFreeFrom_append, hinv.1, hX]
      exact ⟨hdf, par_isDeleteFree_of_onlyLookups _ pad (par_isOnlyLookups_replicate _ _)⟩
    obtain ⟨i, hi_ok⟩ := hAll seq hseq_vs hseq_df hseq_lo hseq_hi
    have hi_alive : res.1.alive i = true := by
      by_contra hna
      have hf : res.1.alive i = false := Bool.eq_false_iff.mpr hna
      rcases (hinv.2 i).2.2 hf with hnv | hgt
      · exact hnv ((par_allSteps_append_iff _ _ _ _ _ _ _).mp hi_ok.1).1
      · have hseq_p : B_p < (execParIOSeqFrom (D i) (M_init i) (c_init i) ∅ seq).2.2.2.2 := by
          dsimp only [seq]; rw [execParIOSeqFrom_append]; dsimp only; omega
        have hle_seq : (execParIOSeqFrom (D i) (M_init i) (c_init i) ∅ seq).2.2.2.2 ≤ T * seq.length := by
          exact_mod_cast hi_ok.2
        have : T * seq.length ≤ B_p := by dsimp [B_p]; nlinarith
        omega
    obtain ⟨hmi, hci, _, halli⟩ := (hinv.2 i).2.1 hi_alive
    have hvalid_i : IsParIODeltaValid (D i) δ (res.1.mem i) (res.1.ram i) (seqSetState ∅ H) := by
      have hend := allStepsParIODeltaValidFrom_prefix (D i) δ (M_init i) (c_init i) ∅ res.1.log []
        (by simpa using halli)
      dsimp only at hend
      rwa [← hmi, ← hci, par_execParIOSeqFrom_set, hinv.1, hX] at hend
    have hcl_i := hclean hrem_pos i hi_alive
    have heval : ∀ x : Fin (2 ^ u),
        (st.rtree (finProdFinEquiv (i, res.1.ram i)) x).eval (concatMem res.1.mem) =
        (execParIOTree (res.1.mem i) ((D i).tree (res.1.ram i) (.lookup x))).2.2.1 := by
      intro x
      dsimp only [st, mkParEnsembleCacheStruct]
      rw [Equiv.symm_apply_apply, shiftParROTree_eval_concatMem,
        capParROTree_eq_self (hWidths i (res.1.ram i) x),
        extractTruncParROTree_eval_empty_of_le (res.1.mem i) L _ (hcl_i x)]
    have hro := par_roTree_amq_valid_of_isDeltaValid (δ := δ) (by omega) hcard_end hvalid_i
      (t_of := fun x => extractTruncParROTree L (fun _ => none) ((D i).tree (res.1.ram i) (.lookup x)))
      (fun x => extractTruncParROTree_eval_empty_of_le (res.1.mem i) L _ (hcl_i x))
    refine ⟨hrem_pos, i, hi_alive, fun x hx => ?_, ?_⟩
    · rw [heval x, ← extractTruncParROTree_eval_empty_of_le (res.1.mem i) L _ (hcl_i x)]
      exact hro.1 x (Finset.mem_inter.mp hx).1
    · have hfilt : (Finset.univ.filter fun x : Fin (2 ^ u) =>
          (st.rtree (finProdFinEquiv (i, res.1.ram i)) x).eval (concatMem res.1.mem) = true) =
        (Finset.univ.filter fun x : Fin (2 ^ u) =>
          (extractTruncParROTree L (fun _ => none) ((D i).tree (res.1.ram i) (.lookup x))).eval
            (res.1.mem i) = true) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [heval x, extractTruncParROTree_eval_empty_of_le (res.1.mem i) L _ (hcl_i x)]
      change ((Finset.univ.filter fun x : Fin (2 ^ u) =>
        (st.rtree (finProdFinEquiv (i, res.1.ram i)) x).eval (concatMem res.1.mem) = true).card : ℝ) ≤
        Λ₀ * (N : ℝ)
      rw [hfilt]; exact hro.2
  let r0 := parCKRun D M_init c_init δ B_p L N []
  have h0 := hStepGood [] trivial (by simp [totalOps])
  let i₀ : Fin K := Classical.choose h0.2
  have hi₀ := Classical.choose_spec h0.2
  let M₀ : Mem bCell ((K * C) * N) := concatMem r0.1.mem
  let v₀ : Fin st.numCache := finProdFinEquiv (i₀, r0.1.ram i₀)
  let pickCache : List (Batch u) → Fin st.numCache := fun H =>
    let res := parCKRun D M_init c_init δ B_p L N H
    if h : ∃ i : Fin K, res.1.alive i = true ∧
        st.IsValidState N Λ₀ (seqSetState ∅ H) (concatMem res.1.mem) (finProdFinEquiv (i, res.1.ram i)) then
      let i := Classical.choose h
      finProdFinEquiv (i, res.1.ram i)
    else v₀
  let P : ParOnlinePlayer st ∅ (N - 1) M₀ v₀ := {
    step := fun H_pref _ bt =>
      let H_next := H_pref ++ [bt]
      (concatMem (parCKRun D M_init c_init δ B_p L N H_next).1.mem, pickCache H_next)
  }
  have hP_track : ∀ H : List (Batch u),
      IsValidBatchSeqFrom Finset.univ ∅ H → totalOps H ≤ N - 1 →
      let res := parCKRun D M_init c_init δ B_p L N H
      P.memOf H = concatMem res.1.mem ∧
      (H ≠ [] → P.cacheOf H = pickCache H) ∧
      P.totalCost H ≤ ∑ j : Fin K, res.1.probes j := by
    intro H hHval hHops
    induction H using List.reverseRecOn with
    | nil =>
        refine ⟨rfl, fun h => False.elim (h rfl), by simp [ParOnlinePlayer.totalCost_nil]⟩
    | append_singleton H bt ih =>
        have hHval_pre : IsValidBatchSeqFrom Finset.univ ∅ H := by
          simpa [List.take_left] using par_isValidBatchSeqFrom_take Finset.univ ∅ (H ++ [bt]) hHval H.length
        have hHops_pre : totalOps H ≤ N - 1 := by
          have : totalOps (H ++ [bt]) = totalOps H + bt.length := by simp [totalOps]
          omega
        obtain ⟨hmem_H, _, hcost_H⟩ := ih hHval_pre hHops_pre
        have hmem_s : P.memOf (H ++ [bt]) =
            concatMem (parCKRun D M_init c_init δ B_p L N (H ++ [bt])).1.mem := by
          simp only [ParOnlinePlayer.memOf, ParOnlinePlayer.run_snoc, P]
        have hcache_s : H ++ [bt] ≠ [] → P.cacheOf (H ++ [bt]) = pickCache (H ++ [bt]) := by
          intro _; simp only [ParOnlinePlayer.cacheOf, ParOnlinePlayer.run_snoc, P]
        have hinv_H := (parCKRun_inv D M_init c_init δ B_p L N H hHval_pre (by omega)).1
        set r := parCKRun D M_init c_init δ B_p L N H
        obtain ⟨hinv1, _, _, _, hpr1⟩ :=
          parCKFoldl_batchOps_spec D M_init c_init δ B_p L r.1 (batchOps bt) hinv_H
        obtain ⟨_, _, _, hpr2, _⟩ :=
          parCKCleanLoop_spec D M_init c_init δ B_p L r.2 ((batchOps bt).foldl (parCKStepOp D δ B_p) r.1) hinv1
        have hstep_j : ∀ j : Fin K,
            r.1.probes j ≤ (parCKRun D M_init c_init δ B_p L N (H ++ [bt])).1.probes j ∧
            Internal.hammingDist (r.1.mem j) ((parCKRun D M_init c_init δ B_p L N (H ++ [bt])).1.mem j) ≤
              (parCKRun D M_init c_init δ B_p L N (H ++ [bt])).1.probes j - r.1.probes j := by
          intro j
          rw [parCKRun_snoc, show parCKRun D M_init c_init δ B_p L N H = r from rfl]
          dsimp only [parCKApplyBatch]
          obtain ⟨hp1, hd1⟩ := hpr1 j
          obtain ⟨hp2, hd2⟩ := hpr2 j
          have htri := Internal.hammingDist_triangle (r.1.mem j)
            (((batchOps bt).foldl (parCKStepOp D δ B_p) r.1).mem j)
            ((parCKCleanLoop D δ B_p L r.2 ((batchOps bt).foldl (parCKStepOp D δ B_p) r.1)).1.mem j)
          exact ⟨le_trans hp1 hp2, by omega⟩
        refine ⟨hmem_s, hcache_s, ?_⟩
        rw [P.totalCost_snoc, hmem_H, hmem_s, hammingDist_concatMem]
        calc P.totalCost H + ∑ j : Fin K, Internal.hammingDist (r.1.mem j)
                ((parCKRun D M_init c_init δ B_p L N (H ++ [bt])).1.mem j)
            ≤ (∑ j : Fin K, r.1.probes j) +
              ∑ j : Fin K, ((parCKRun D M_init c_init δ B_p L N (H ++ [bt])).1.probes j - r.1.probes j) :=
              Nat.add_le_add hcost_H (Finset.sum_le_sum fun j _ => (hstep_j j).2)
          _ = ∑ j : Fin K, (r.1.probes j +
                ((parCKRun D M_init c_init δ B_p L N (H ++ [bt])).1.probes j - r.1.probes j)) :=
              (Finset.sum_add_distrib).symm
          _ = ∑ j : Fin K, (parCKRun D M_init c_init δ B_p L N (H ++ [bt])).1.probes j := by
              refine Finset.sum_congr rfl fun j _ => ?_; have := (hstep_j j).1; omega
  have hKC1 : 1 ≤ K * C := Nat.mul_pos (by omega) (by omega)
  have hT'1 : 1 ≤ 4 * K * T := by nlinarith
  have hN'lo : (N : ℝ) / (β : ℝ) ^ (1 : ℕ) ≤ ((N - 1 : ℕ) : ℝ) := by
    rw [pow_one, div_le_iff₀ (by positivity)]
    have hnat : N ≤ (N - 1) * β :=
      le_trans (show N ≤ (N - 1) * 2 by omega) (Nat.mul_le_mul_left _ (by omega))
    exact_mod_cast hnat
  obtain ⟨H, hHval, _hHlen, hHwin⟩ :=
    par_inductive_depth_lower_bound ws (C := K * C) (kC := 0) (T' := 4 * K * T)
      (a := 0) (b := 1) (c := 0) (lam := 0) (β := β) (Λ₀ := Λ₀)
      hN hKC1 hT'1 hβ1 hw24 hbCell_le hlogS_le hβwEff hβT hΛ₀ hβN
      (by simpa [Nat.zero_add, parDepthExp, Λ₀] using hβU)
      st (N - 1) Λ₀ (by omega) hN'lo (by omega)
      (by simp) le_rfl hB_cat hΛ₀ (by simp) (by simp) ∅ (by simp) M₀ v₀ hi₀.2 P
  rcases hHwin with ⟨i, hi1, hi2, hnv⟩ | hcost_gt
  · have htake_val := par_isValidBatchSeqFrom_take Finset.univ ∅ H hHval.2.2 i
    have htake_ops := le_trans (par_totalOps_take_le H i) hHval.2.1
    have hgood_i := hStepGood (H.take i) htake_val htake_ops
    have hne : H.take i ≠ [] := by
      intro h0; have := congrArg List.length h0
      rw [List.length_take_of_le hi2] at this; simp at this; omega
    obtain ⟨hmem_i, hcache_i, _⟩ := hP_track (H.take i) htake_val htake_ops
    rw [hmem_i, hcache_i hne] at hnv
    have hpick_valid :
        st.IsValidState N Λ₀ (seqSetState ∅ (H.take i))
          (concatMem (parCKRun D M_init c_init δ B_p L N (H.take i)).1.mem) (pickCache (H.take i)) := by
      dsimp only [pickCache]
      exact dite_apply_pos hgood_i.2 (Classical.choose_spec hgood_i.2).2
    exact hnv hpick_valid
  · have hinv_H := (parCKRun_inv D M_init c_init δ B_p L N H hHval.2.2 (le_trans hHval.2.1 (Nat.sub_le N 1))).1
    have hcost_H := (hP_track H hHval.2.2 hHval.2.1).2.2
    have hsum_le : ∑ j : Fin K, (parCKRun D M_init c_init δ B_p L N H).1.probes j ≤ K * B_p := by
      calc ∑ j : Fin K, (parCKRun D M_init c_init δ B_p L N H).1.probes j
          ≤ ∑ _j : Fin K, B_p := Finset.sum_le_sum fun j _ => (hinv_H.2 j).1
        _ = K * B_p := by simp
    have hKBp : K * B_p ≤ 4 * K * T * (N - 1) := by
      dsimp [B_p]
      have h2N : 2 * N ≤ 4 * (N - 1) := by omega
      calc K * (2 * T * N) = (K * T) * (2 * N) := by ring
        _ ≤ (K * T) * (4 * (N - 1)) := Nat.mul_le_mul_left _ h2N
        _ = 4 * K * T * (N - 1) := by ring
    omega

/-! ## 5. Theorem 9(a) & 9(b): `Ω((log log N / log log log N)^{1/k})` & 1-Round-Adaptive Lower Bounds -/

/-- Shared base-`β` exponent check for Theorem 9(a), 9(b), and 9(c)(2):
given `x ≥ 64`, `2^x = R`, `E ≤ 2^{7 x / 12}`, `log₂ β₁ ≤ x`, and `β = max β₁ W`,
we obtain `E * log₂ β ≤ (1 / 4) * R * max (log₂ W) 1`. -/
private lemma par_E_mul_log_beta_le_quarter
    {x R E : ℝ} {β₁ W : ℕ}
    (hx64 : 64 ≤ x)
    (hR : (2 : ℝ) ^ x = R)
    (hE_le : E ≤ (2 : ℝ) ^ ((7 / 12 : ℝ) * x))
    (_hE_nn : 0 ≤ E)
    (_hW1 : 1 ≤ W)
    (hβ₁_pos : 1 ≤ β₁)
    (hlogβ₁ : Real.logb 2 (β₁ : ℝ) ≤ x) :
    E * Real.logb 2 ((max β₁ W : ℕ) : ℝ) ≤ (1 / 4 : ℝ) * (R * max (Real.logb 2 (W : ℝ)) 1) := by
  have hmaxW : (1 : ℝ) ≤ max (Real.logb 2 (W : ℝ)) 1 := le_max_right _ _
  have hlogβ_le : Real.logb 2 ((max β₁ W : ℕ) : ℝ) ≤
      (2 : ℝ) ^ (x / 4) * max (Real.logb 2 (W : ℝ)) 1 := by
    have hx4 : x ≤ (2 : ℝ) ^ (x / 4) := by
      have := par_rpow_two_ge_four_mul (t := x / 4) (by linarith); linarith
    have h1_le_2x4 : (1 : ℝ) ≤ (2 : ℝ) ^ (x / 4) := Real.one_le_rpow (by norm_num) (by linarith)
    rcases le_total β₁ W with hle | hle
    · rw [max_eq_right hle]
      calc Real.logb 2 (W : ℝ) ≤ 1 * max (Real.logb 2 (W : ℝ)) 1 := by rw [one_mul]; exact le_max_left _ _
        _ ≤ (2 : ℝ) ^ (x / 4) * max (Real.logb 2 (W : ℝ)) 1 := by gcongr
    · rw [max_eq_left hle]
      calc Real.logb 2 (β₁ : ℝ) ≤ x := hlogβ₁
        _ ≤ (2 : ℝ) ^ (x / 4) := hx4
        _ = (2 : ℝ) ^ (x / 4) * 1 := (mul_one _).symm
        _ ≤ (2 : ℝ) ^ (x / 4) * max (Real.logb 2 (W : ℝ)) 1 := by gcongr
  have hlogβ_nn : 0 ≤ Real.logb 2 ((max β₁ W : ℕ) : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast le_trans hβ₁_pos (le_max_left _ _))
  have hpow_le : (2 : ℝ) ^ ((7 / 12 : ℝ) * x) * (2 : ℝ) ^ (x / 4) ≤ (1 / 4 : ℝ) * R := by
    rw [← Real.rpow_add (by norm_num)]
    have h1 : (2 : ℝ) ^ ((7 / 12 : ℝ) * x + x / 4) ≤ (2 : ℝ) ^ (x - 2) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have h2 : (2 : ℝ) ^ (x - 2) = (1 / 4 : ℝ) * R := by
      rw [Real.rpow_sub (by norm_num), show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num, hR]; ring
    linarith
  calc E * Real.logb 2 ((max β₁ W : ℕ) : ℝ)
      ≤ (2 : ℝ) ^ ((7 / 12 : ℝ) * x) * ((2 : ℝ) ^ (x / 4) * max (Real.logb 2 (W : ℝ)) 1) :=
        mul_le_mul hE_le hlogβ_le hlogβ_nn (by positivity)
    _ = ((2 : ℝ) ^ ((7 / 12 : ℝ) * x) * (2 : ℝ) ^ (x / 4)) * max (Real.logb 2 (W : ℝ)) 1 := by ring
    _ ≤ ((1 / 4 : ℝ) * R) * max (Real.logb 2 (W : ℝ)) 1 := by gcongr
    _ = (1 / 4 : ℝ) * (R * max (Real.logb 2 (W : ℝ)) 1) := by ring

/-- **Theorem 9(a) (Unified decoupled `k`-round parallel amortized lower bound):**
Improves `Ω(log log log N)` exponentially to `Ω((log log N / log log log N)^{1/k})` for all
`k`-round parallel dynamic dictionaries and `δ`-AMQs with mutable internal RAM `M_ram ≤ √N`.
Matches `PROOF.md` §10.4 Theorem 9(a) verbatim. -/
theorem thm9a_k_round_parallel_amortized_lower_bound
    (N u bCell S M_ram k : ℕ) (δ T : ℝ)
    (hN : 16 ≤ N)
    (_hu : 1 ≤ u)
    (_hbCell : 1 ≤ bCell)
    (_hS : 1 ≤ S)
    (hk : 1 ≤ k)
    (hMram : (M_ram : ℝ) ≤ Real.sqrt (N : ℝ))
    (hδ0 : 0 ≤ δ)
    (_hδ1 : δ < 1)
    (hT : 1 ≤ T)
    (hReff :
      let C : ℕ := max 1 (Nat.ceil ((S : ℝ) / (N : ℝ)))
      let W_eff : ℕ := effWidth bCell (C * N)
      (2 : ℝ) ^ (64 : ℕ) ≤
        min (Real.logb 2 (N : ℝ)) (decHeadroom N u δ) / max (Real.logb 2 (W_eff : ℝ)) 1)
    (D : ParMembershipStructure u bCell S M_ram)
    (M_init : Mem bCell S) (c_init : Fin (2 ^ M_ram))
    (hRounds : ∀ (c : Fin (2 ^ M_ram)) (x : Fin (2 ^ u)), (D.tree c (.lookup x)).HasIOReadRounds k)
    (hD : ∀ seq : List (Op u),
      IsValidSeq N u seq → IsDeleteFreeDistinct seq →
      N ≤ seq.length → seq.length ≤ 2 * N →
      CorrectlyExecutesParIODeltaAMQWithinAmortizedFrom D M_init c_init δ seq T) :
    let C : ℕ := max 1 (Nat.ceil ((S : ℝ) / (N : ℝ)))
    let W_eff : ℕ := effWidth bCell (C * N)
    let R_eff : ℝ := min (Real.logb 2 (N : ℝ)) (decHeadroom N u δ) / max (Real.logb 2 (W_eff : ℝ)) 1
    let R_space : ℝ := decHeadroom N u δ / max (Real.logb 2 (C : ℝ)) 1
    min ((1 / 32 : ℝ) * (Real.logb 2 R_eff / Real.logb 2 (Real.logb 2 R_eff)) ^ ((1 : ℝ) / (k : ℝ)) - 1)
      (R_space / (16 * (k : ℝ)) - 1) < T := by
  dsimp only
  set C : ℕ := max 1 (Nat.ceil ((S : ℝ) / (N : ℝ)))
  set W_eff : ℕ := effWidth bCell (C * N)
  set H : ℝ := decHeadroom N u δ
  set R_eff : ℝ := min (Real.logb 2 (N : ℝ)) H / max (Real.logb 2 (W_eff : ℝ)) 1
  set R_space : ℝ := H / max (Real.logb 2 (C : ℝ)) 1
  have hC1 : 1 ≤ C := le_max_left 1 _
  have hSC : S ≤ C * N := par_ceil_div_le_mul (by omega)
  have hW24 : 24 ≤ W_eff := twentyfour_le_effWidth bCell (C * N)
  have hmaxW_pos : (0 : ℝ) < max (Real.logb 2 (W_eff : ℝ)) 1 :=
    lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hReff_pos : 0 < R_eff := lt_of_lt_of_le (by positivity) hReff
  have hmin_eq : R_eff * max (Real.logb 2 (W_eff : ℝ)) 1 = min (Real.logb 2 (N : ℝ)) H :=
    div_mul_cancel₀ _ hmaxW_pos.ne'
  by_contra hle
  push Not at hle
  obtain ⟨hT_eff, hT_space⟩ := le_min_iff.mp hle
  set x : ℝ := Real.logb 2 R_eff
  have hx64 : (64 : ℝ) ≤ x := by
    calc (64 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (64 : ℕ)) := (par_logb_two_pow_nat 64).symm
      _ ≤ Real.logb 2 R_eff := Real.logb_le_logb_of_le (by norm_num) (by positivity) hReff
  have hlogx6 : (6 : ℝ) ≤ Real.logb 2 x := by
    calc (6 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (6 : ℕ)) := (par_logb_two_pow_nat 6).symm
      _ ≤ Real.logb 2 x := Real.logb_le_logb_of_le (by norm_num) (by positivity) (by norm_num; exact hx64)
  have hxpos : 0 < x := by linarith
  have hlogxpos : 0 < Real.logb 2 x := by linarith
  have h2R_x : (2 : ℝ) ^ x = R_eff := Real.rpow_logb (by norm_num) (by norm_num) hReff_pos
  set T_int : ℕ := Nat.ceil T
  have hTint1 : 1 ≤ T_int := Nat.ceil_pos.mpr (by linarith)
  have hTint_lt : (T_int : ℝ) < T + 1 := Nat.ceil_lt_add_one (by linarith)
  set L : ℕ := 2 * T_int
  set ws : List ℕ := List.replicate k L
  set uw : ℕ := L + 1
  have huw_ge3 : 3 ≤ uw := by dsimp [uw, L]; omega
  have huw_le : (uw : ℝ) ≤ (1 / 10 : ℝ) * (x / Real.logb 2 x) ^ ((1 : ℝ) / (k : ℝ)) := by
    have h1 : (uw : ℝ) ≤ 3 * (T + 1) := by dsimp [uw, L]; push_cast; linarith
    have h2 : T + 1 ≤ (1 / 32 : ℝ) * (x / Real.logb 2 x) ^ ((1 : ℝ) / (k : ℝ)) := by linarith
    have hpow_nn : 0 ≤ (x / Real.logb 2 x) ^ ((1 : ℝ) / (k : ℝ)) := by positivity
    nlinarith
  have huw_pow_le : (uw : ℝ) ^ k ≤ x / (10 * Real.logb 2 x) := by
    have h1 := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (uw : ℝ)) huw_le k
    rw [mul_pow, ← Real.rpow_natCast ((x / Real.logb 2 x) ^ _),
      ← Real.rpow_mul (by positivity : 0 ≤ x / Real.logb 2 x),
      one_div_mul_cancel (by positivity : (k : ℝ) ≠ 0), Real.rpow_one] at h1
    have h10k : (1 / 10 : ℝ) ^ k ≤ 1 / 10 := by
      have := pow_le_pow_of_le_one (by positivity : (0 : ℝ) ≤ 1 / 10) (by norm_num) hk
      simpa using this
    calc (uw : ℝ) ^ k ≤ (1 / 10 : ℝ) ^ k * (x / Real.logb 2 x) := h1
      _ ≤ (1 / 10 : ℝ) * (x / Real.logb 2 x) :=
          mul_le_mul_of_nonneg_right h10k (by positivity)
      _ = x / (10 * Real.logb 2 x) := by ring
  have huw_le_x : (uw : ℝ) ≤ x := by
    have h1 : (uw : ℝ) ≤ (uw : ℝ) ^ k := le_self_pow₀ (by exact_mod_cast (show 1 ≤ uw by omega)) (by omega)
    have h2 : x / (10 * Real.logb 2 x) ≤ x := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    linarith
  have hlog256uw : Real.logb 2 (256 * (uw : ℝ)) ≤ (7 / 3 : ℝ) * Real.logb 2 x := by
    have h256 : Real.logb 2 (256 : ℝ) = 8 := by
      rw [show (256 : ℝ) = (2 : ℝ) ^ (8 : ℕ) by norm_num, par_logb_two_pow_nat]; norm_num
    rw [Real.logb_mul (by norm_num) (by positivity), h256]
    have hlu := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) huw_le_x
    linarith
  have hE_le : ((parDepthExp ws : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((7 / 12 : ℝ) * x) := by
    have hnat : parDepthExp ws ≤ (256 * uw) ^ (2 * uw ^ k) := parDepthExp_replicate_le k L
    have hcast : ((parDepthExp ws : ℕ) : ℝ) ≤ (256 * (uw : ℝ)) ^ (2 * uw ^ k) := by
      exact_mod_cast hnat
    have heq : (256 * (uw : ℝ)) ^ (2 * uw ^ k) =
        (2 : ℝ) ^ ((2 * (uw : ℝ) ^ k) * Real.logb 2 (256 * (uw : ℝ))) := by
      rw [mul_comm (2 * (uw : ℝ) ^ k), Real.rpow_mul (by norm_num),
        Real.rpow_logb (by norm_num) (by norm_num) (by positivity),
        show (2 * (uw : ℝ) ^ k) = ((2 * uw ^ k : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
    have hexp : (2 * (uw : ℝ) ^ k) * Real.logb 2 (256 * (uw : ℝ)) ≤ (7 / 12 : ℝ) * x := by
      have hlog_nn : 0 ≤ Real.logb 2 (256 * (uw : ℝ)) :=
        Real.logb_nonneg (by norm_num) (by
          have : (3 : ℝ) ≤ (uw : ℝ) := by exact_mod_cast huw_ge3
          linarith)
      calc (2 * (uw : ℝ) ^ k) * Real.logb 2 (256 * (uw : ℝ))
          ≤ (2 * (x / (10 * Real.logb 2 x))) * ((7 / 3 : ℝ) * Real.logb 2 x) :=
            mul_le_mul (by linarith) hlog256uw hlog_nn (by positivity)
        _ = (7 / 15 : ℝ) * x := by field_simp [hlogxpos.ne']; ring
        _ ≤ (7 / 12 : ℝ) * x := by linarith
    calc ((parDepthExp ws : ℕ) : ℝ)
        ≤ (2 : ℝ) ^ ((2 * (uw : ℝ) ^ k) * Real.logb 2 (256 * (uw : ℝ))) := heq ▸ hcast
      _ ≤ (2 : ℝ) ^ ((7 / 12 : ℝ) * x) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
  have hsum_eq : ws.sum = k * L := by simp [ws]
  have hkL_le : k * L ≤ uw ^ k := par_mul_le_pow_succ hk (by dsimp [L]; omega)
  let β₁ : ℕ := 1000000 * 21 ^ ws.sum * (2 * T_int)
  let β : ℕ := max β₁ W_eff
  have hβ₁_ge : 1000000 ≤ β₁ := by
    have h1 : 1 ≤ 21 ^ ws.sum := Nat.one_le_pow _ _ (by norm_num)
    calc 1000000 = 1000000 * 1 * 1 := by ring
      _ ≤ 1000000 * 21 ^ ws.sum * (2 * T_int) := Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) (by omega)
  have hβ1 : 1000000 ≤ β := le_trans hβ₁_ge (le_max_left _ _)
  have hlogβ₁ : Real.logb 2 (β₁ : ℝ) ≤ x := by
    have hβ₁_pow : β₁ ≤ 2 ^ (20 + 6 * uw ^ k) := by
      have ha : 1000000 ≤ 2 ^ 20 := by norm_num
      have hb : 21 ^ ws.sum ≤ 2 ^ (5 * (k * L)) := by
        rw [hsum_eq]
        calc 21 ^ (k * L) ≤ (2 ^ 5) ^ (k * L) := Nat.pow_le_pow_left (by norm_num) _
          _ = 2 ^ (5 * (k * L)) := by rw [← pow_mul]
      have hc : 2 * T_int ≤ 2 ^ (k * L) :=
        le_trans (par_nat_le_two_pow L) (Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_left L hk))
      calc β₁ ≤ 2 ^ 20 * 2 ^ (5 * (k * L)) * 2 ^ (k * L) := Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc
        _ = 2 ^ (20 + 6 * (k * L)) := by rw [← pow_add, ← pow_add]; congr 1; ring
        _ ≤ 2 ^ (20 + 6 * uw ^ k) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h1 : Real.logb 2 (β₁ : ℝ) ≤ ((20 + 6 * uw ^ k : ℕ) : ℝ) := by
      calc Real.logb 2 (β₁ : ℝ)
          ≤ Real.logb 2 ((2 : ℝ) ^ (20 + 6 * uw ^ k)) :=
            Real.logb_le_logb_of_le (by norm_num) (by positivity) (by exact_mod_cast hβ₁_pow)
        _ = ((20 + 6 * uw ^ k : ℕ) : ℝ) := par_logb_two_pow_nat _
    have h2 : (uw : ℝ) ^ k ≤ x / 60 := by
      refine le_trans huw_pow_le ?_
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    push_cast at h1; linarith
  have hElogβ : ((parDepthExp ws : ℕ) : ℝ) * Real.logb 2 (β : ℝ) ≤
      (1 / 4 : ℝ) * min (Real.logb 2 (N : ℝ)) H := by
    rw [← hmin_eq]
    exact par_E_mul_log_beta_le_quarter hx64 h2R_x hE_le (Nat.cast_nonneg _)
      (by omega) (by omega) hlogβ₁
  have hβpos : (0 : ℝ) < (β : ℝ) := by positivity
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hβE_eq : ((β ^ parDepthExp ws : ℕ) : ℝ) =
      (2 : ℝ) ^ (((parDepthExp ws : ℕ) : ℝ) * Real.logb 2 (β : ℝ)) := by
    push_cast
    rw [mul_comm ((parDepthExp ws : ℕ) : ℝ), Real.rpow_mul (by norm_num),
      Real.rpow_logb (by norm_num) (by norm_num) hβpos, Real.rpow_natCast]
  have hβE_le_sqrtN : ((β ^ parDepthExp ws : ℕ) : ℝ) ≤ Real.sqrt (N : ℝ) := by
    rw [hβE_eq, Real.sqrt_eq_rpow]
    have hN_half : (N : ℝ) ^ (1 / 2 : ℝ) = (2 : ℝ) ^ ((1 / 2 : ℝ) * Real.logb 2 (N : ℝ)) := by
      rw [mul_comm (1 / 2 : ℝ), Real.rpow_mul (by norm_num),
        Real.rpow_logb (by norm_num) (by norm_num) hNpos]
    rw [hN_half]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hlogN_nn : 0 ≤ Real.logb 2 (N : ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ N by omega))
    have hmin_le := min_le_left (Real.logb 2 (N : ℝ)) H
    linarith
  have hβN : β ^ parDepthExp ws ≤ N := by
    have hsq_le : Real.sqrt (N : ℝ) ≤ (N : ℝ) := by
      have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
      have hN2 : (N : ℝ) ≤ (N : ℝ) ^ 2 := by
        simpa [one_mul, sq] using mul_le_mul_of_nonneg_right h1 hNpos.le
      exact (Real.sqrt_le_left hNpos.le).mpr hN2
    exact_mod_cast le_trans hβE_le_sqrtN hsq_le
  have hMram_le : (M_ram : ℝ) ≤ (N : ℝ) / (β : ℝ) ^ parDExp ws := by
    have hd_le : (β : ℝ) ^ parDExp ws ≤ (β : ℝ) ^ parDepthExp ws :=
      pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ β by omega)) (parDExp_le_parDepthExp ws)
    have hsq_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
    have hdiv : Real.sqrt (N : ℝ) = (N : ℝ) / Real.sqrt (N : ℝ) := by
      rw [eq_div_iff hsq_pos.ne', Real.mul_self_sqrt hNpos.le]
    calc (M_ram : ℝ) ≤ Real.sqrt (N : ℝ) := hMram
      _ = (N : ℝ) / Real.sqrt (N : ℝ) := hdiv
      _ ≤ (N : ℝ) / (β : ℝ) ^ parDepthExp ws :=
          div_le_div_of_nonneg_left hNpos.le (by positivity) (by exact_mod_cast hβE_le_sqrtN)
      _ ≤ (N : ℝ) / (β : ℝ) ^ parDExp ws :=
          div_le_div_of_nonneg_left hNpos.le (by positivity) hd_le
  have hClog : ((ws.sum : ℕ) : ℝ) * Real.logb 2 (C : ℝ) ≤ (1 / 8 : ℝ) * H := by
    have hmaxC_pos : (0 : ℝ) < max (Real.logb 2 (C : ℝ)) 1 :=
      lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have h1 : (T_int : ℝ) * (16 * (k : ℝ)) ≤ R_space := by
      have hkpos : (0 : ℝ) < 16 * (k : ℝ) := by positivity
      have hT1 : (T_int : ℝ) ≤ R_space / (16 * (k : ℝ)) := by linarith
      exact (le_div_iff₀ hkpos).mp hT1
    have h2 : ((ws.sum : ℕ) : ℝ) * max (Real.logb 2 (C : ℝ)) 1 ≤ (1 / 8 : ℝ) * H := by
      have hRmul : R_space * max (Real.logb 2 (C : ℝ)) 1 = H := div_mul_cancel₀ _ hmaxC_pos.ne'
      have hwsR : ((ws.sum : ℕ) : ℝ) = 2 * (k : ℝ) * (T_int : ℝ) := by
        rw [hsum_eq]; dsimp [L]; push_cast; ring
      rw [hwsR]
      have hmul := mul_le_mul_of_nonneg_right h1 hmaxC_pos.le
      rw [hRmul] at hmul
      linarith
    have hleC : Real.logb 2 (C : ℝ) ≤ max (Real.logb 2 (C : ℝ)) 1 := le_max_left _ _
    have hws_nn : (0 : ℝ) ≤ ((ws.sum : ℕ) : ℝ) := Nat.cast_nonneg _
    exact le_trans (mul_le_mul_of_nonneg_left hleC hws_nn) h2
  have hβU : (N : ℝ) * (C : ℝ) ^ ws.sum * (1 + δ * (2 : ℝ) ^ u / (N : ℝ)) *
      (β : ℝ) ^ parDepthExp ws ≤ (2 : ℝ) ^ u := by
    have hCpos : (0 : ℝ) < (C : ℝ) := by positivity
    have hC_eq : (C : ℝ) ^ ws.sum = (2 : ℝ) ^ (((ws.sum : ℕ) : ℝ) * Real.logb 2 (C : ℝ)) := by
      rw [mul_comm ((ws.sum : ℕ) : ℝ), Real.rpow_mul (by norm_num),
        Real.rpow_logb (by norm_num) (by norm_num) hCpos, Real.rpow_natCast]
    have hNΛ := par_decHeadroom_mul_le (show 1 ≤ N by omega) (u := u) hδ0
    have hElogH : ((parDepthExp ws : ℕ) : ℝ) * Real.logb 2 (β : ℝ) ≤ (1 / 4 : ℝ) * H :=
      le_trans hElogβ (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num))
    have hH_nn : 0 ≤ H := by
      have : (0 : ℝ) ≤ min (Real.logb 2 (N : ℝ)) H := by
        rw [← hmin_eq]; exact mul_nonneg hReff_pos.le hmaxW_pos.le
      exact le_trans this (min_le_right _ _)
    calc (N : ℝ) * (C : ℝ) ^ ws.sum * (1 + δ * (2 : ℝ) ^ u / (N : ℝ)) * (β : ℝ) ^ parDepthExp ws
        = ((N : ℝ) * (1 + δ * (2 : ℝ) ^ u / (N : ℝ))) *
            ((C : ℝ) ^ ws.sum * ((β ^ parDepthExp ws : ℕ) : ℝ)) := by push_cast; ring
      _ ≤ (2 : ℝ) ^ ((u : ℝ) - H) *
            ((2 : ℝ) ^ (((ws.sum : ℕ) : ℝ) * Real.logb 2 (C : ℝ)) *
              (2 : ℝ) ^ (((parDepthExp ws : ℕ) : ℝ) * Real.logb 2 (β : ℝ))) := by
          rw [← hC_eq, ← hβE_eq]
          exact mul_le_mul_of_nonneg_right hNΛ (by positivity)
      _ = (2 : ℝ) ^ (((u : ℝ) - H) +
            (((ws.sum : ℕ) : ℝ) * Real.logb 2 (C : ℝ) +
              ((parDepthExp ws : ℕ) : ℝ) * Real.logb 2 (β : ℝ))) := by
          rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
      _ ≤ (2 : ℝ) ^ (u : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = (2 : ℝ) ^ u := Real.rpow_natCast 2 u
  obtain ⟨seq, hval, hdf, hlo, hhi, hbad⟩ :=
    par_symmetric_amortized_lower_bound_rounds N u bCell W_eff C k T_int β M_ram δ
      hN hC1 hTint1 hδ0 hβ1 hW24 (bCell_le_effWidth bCell (C * N))
      (two_mul_clog_le_effWidth bCell (C * N)) (le_max_right _ _) (le_max_left _ _)
      hMram_le hβN hβU (embedParIOStructure hSC D)
      (fun c x => embedParIOTree_readRounds hSC _ (hRounds c x)) (padIOMem hSC M_init) c_init
  rw [correctlyExecutesParIODeltaAMQWithinAmortizedFrom_embedParIOStructure] at hbad
  have hok := hD seq hval hdf hlo hhi
  exact hbad ⟨hok.1, le_trans hok.2 (mul_le_mul_of_nonneg_right (Nat.le_ceil T) (Nat.cast_nonneg _))⟩

/-- **Theorem 9(a) (`k = 1` specialization — 1-round parallel structures with `M_ram ≤ √N`):**
Gives `min ((1 / 32) * (log₂ R_eff / log₂ log₂ R_eff) - 1) (R_space / 16 - 1) < T`. -/
theorem thm9a_one_round_parallel_amortized_lower_bound
    (N u bCell S M_ram : ℕ) (δ T : ℝ)
    (hN : 16 ≤ N) (hu : 1 ≤ u) (hbCell : 1 ≤ bCell) (hS : 1 ≤ S)
    (hMram : (M_ram : ℝ) ≤ Real.sqrt (N : ℝ))
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hT : 1 ≤ T)
    (hReff :
      let C : ℕ := max 1 (Nat.ceil ((S : ℝ) / (N : ℝ)))
      let W_eff : ℕ := effWidth bCell (C * N)
      (2 : ℝ) ^ (64 : ℕ) ≤
        min (Real.logb 2 (N : ℝ)) (decHeadroom N u δ) / max (Real.logb 2 (W_eff : ℝ)) 1)
    (D : ParMembershipStructure u bCell S M_ram)
    (M_init : Mem bCell S) (c_init : Fin (2 ^ M_ram))
    (hRounds : ∀ (c : Fin (2 ^ M_ram)) (x : Fin (2 ^ u)), (D.tree c (.lookup x)).HasIOReadRounds 1)
    (hD : ∀ seq : List (Op u),
      IsValidSeq N u seq → IsDeleteFreeDistinct seq →
      N ≤ seq.length → seq.length ≤ 2 * N →
      CorrectlyExecutesParIODeltaAMQWithinAmortizedFrom D M_init c_init δ seq T) :
    let C : ℕ := max 1 (Nat.ceil ((S : ℝ) / (N : ℝ)))
    let W_eff : ℕ := effWidth bCell (C * N)
    let R_eff : ℝ := min (Real.logb 2 (N : ℝ)) (decHeadroom N u δ) / max (Real.logb 2 (W_eff : ℝ)) 1
    let R_space : ℝ := decHeadroom N u δ / max (Real.logb 2 (C : ℝ)) 1
    min ((1 / 32 : ℝ) * (Real.logb 2 R_eff / Real.logb 2 (Real.logb 2 R_eff)) - 1)
      (R_space / 16 - 1) < T := by
  have h := thm9a_k_round_parallel_amortized_lower_bound N u bCell S M_ram 1 δ T
    hN hu hbCell hS le_rfl hMram hδ0 hδ1 hT hReff D M_init c_init hRounds hD
  simpa using h

/-- **Theorem 9(b) (True 1-round-adaptive `[1, *]` amortized lower bound, including `M_ram = 0`):**
Establishes a dynamic-vs.-static separation: static `[1, 2]` achieves `O(1)` probes in linear
space with `M_ram = 0`, whereas dynamic `[1, *]` requires `Ω(log log N / log log log N)`
amortized probes even with `M_ram ≤ √N`. Matches `PROOF.md` §10.4 Theorem 9(b) verbatim. -/
theorem thm9b_one_round_adaptive_amortized_lower_bound
    (N u bCell S M_ram : ℕ) (δ T : ℝ)
    (hN : 16 ≤ N)
    (_hu : 1 ≤ u)
    (_hbCell : 1 ≤ bCell)
    (_hS : 1 ≤ S)
    (hMram : (M_ram : ℝ) ≤ Real.sqrt (N : ℝ))
    (hδ0 : 0 ≤ δ)
    (_hδ1 : δ < 1)
    (hT : 1 ≤ T)
    (hReff :
      let C : ℕ := max 1 (Nat.ceil ((S : ℝ) / (N : ℝ)))
      let W_eff : ℕ := effWidth bCell (C * N)
      (2 : ℝ) ^ (64 : ℕ) ≤
        min (Real.logb 2 (N : ℝ)) (decHeadroom N u δ) / max (Real.logb 2 (W_eff : ℝ)) 1)
    (D : ParMembershipStructure u bCell S M_ram)
    (M_init : Mem bCell S) (c_init : Fin (2 ^ M_ram))
    (hRounds : ∀ (c : Fin (2 ^ M_ram)) (x : Fin (2 ^ u)), (D.tree c (.lookup x)).HasIOReadRounds 2)
    (hWidth1 : ∀ (c : Fin (2 ^ M_ram)) (x : Fin (2 ^ u)),
      (D.tree c (.lookup x)).HasIORound1WidthAtMost 1)
    (hD : ∀ seq : List (Op u),
      IsValidSeq N u seq → IsDeleteFreeDistinct seq →
      N ≤ seq.length → seq.length ≤ 2 * N →
      CorrectlyExecutesParIODeltaAMQWithinAmortizedFrom D M_init c_init δ seq T) :
    let C : ℕ := max 1 (Nat.ceil ((S : ℝ) / (N : ℝ)))
    let W_eff : ℕ := effWidth bCell (C * N)
    let R_eff : ℝ := min (Real.logb 2 (N : ℝ)) (decHeadroom N u δ) / max (Real.logb 2 (W_eff : ℝ)) 1
    let R_space : ℝ := decHeadroom N u δ / max (Real.logb 2 (C : ℝ)) 1
    min ((1 / 32 : ℝ) * (Real.logb 2 R_eff / Real.logb 2 (Real.logb 2 R_eff)) - 1)
      (R_space / 16 - 1) < T := by
  dsimp only
  set C : ℕ := max 1 (Nat.ceil ((S : ℝ) / (N : ℝ)))
  set W_eff : ℕ := effWidth bCell (C * N)
  set H : ℝ := decHeadroom N u δ
  set R_eff : ℝ := min (Real.logb 2 (N : ℝ)) H / max (Real.logb 2 (W_eff : ℝ)) 1
  set R_space : ℝ := H / max (Real.logb 2 (C : ℝ)) 1
  have hC1 : 1 ≤ C := le_max_left 1 _
  have hSC : S ≤ C * N := par_ceil_div_le_mul (by omega)
  have hW24 : 24 ≤ W_eff := twentyfour_le_effWidth bCell (C * N)
  have hmaxW_pos : (0 : ℝ) < max (Real.logb 2 (W_eff : ℝ)) 1 :=
    lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hReff_pos : 0 < R_eff := lt_of_lt_of_le (by positivity) hReff
  have hmin_eq : R_eff * max (Real.logb 2 (W_eff : ℝ)) 1 = min (Real.logb 2 (N : ℝ)) H :=
    div_mul_cancel₀ _ hmaxW_pos.ne'
  by_contra hle
  push Not at hle
  obtain ⟨hT_eff, hT_space⟩ := le_min_iff.mp hle
  set x : ℝ := Real.logb 2 R_eff
  have hx64 : (64 : ℝ) ≤ x := by
    calc (64 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (64 : ℕ)) := (par_logb_two_pow_nat 64).symm
      _ ≤ Real.logb 2 R_eff := Real.logb_le_logb_of_le (by norm_num) (by positivity) hReff
  have hlogx6 : (6 : ℝ) ≤ Real.logb 2 x := by
    calc (6 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (6 : ℕ)) := (par_logb_two_pow_nat 6).symm
      _ ≤ Real.logb 2 x := Real.logb_le_logb_of_le (by norm_num) (by positivity) (by norm_num; exact hx64)
  have hxpos : 0 < x := by linarith
  have hlogxpos : 0 < Real.logb 2 x := by linarith
  have h2R_x : (2 : ℝ) ^ x = R_eff := Real.rpow_logb (by norm_num) (by norm_num) hReff_pos
  set T_int : ℕ := Nat.ceil T
  have hTint1 : 1 ≤ T_int := Nat.ceil_pos.mpr (by linarith)
  have hTint_lt : (T_int : ℝ) < T + 1 := Nat.ceil_lt_add_one (by linarith)
  set L : ℕ := 2 * T_int
  set ws : List ℕ := [1, L]
  set uw : ℕ := L + 1
  have huw_ge3 : 3 ≤ uw := by dsimp [uw, L]; omega
  have huw_le : (uw : ℝ) ≤ (3 / 32 : ℝ) * (x / Real.logb 2 x) := by
    have h1 : (uw : ℝ) ≤ 3 * (T + 1) := by dsimp [uw, L]; push_cast; linarith
    linarith
  have huw_le_x : (uw : ℝ) ≤ x := by
    have h1 : (3 / 32 : ℝ) * (x / Real.logb 2 x) ≤ x := by
      have : x / Real.logb 2 x ≤ x := (div_le_iff₀ hlogxpos).mpr (by nlinarith)
      linarith
    linarith
  have hlog256uw : Real.logb 2 (256 * (uw : ℝ)) ≤ (7 / 3 : ℝ) * Real.logb 2 x := by
    have h256 : Real.logb 2 (256 : ℝ) = 8 := by
      rw [show (256 : ℝ) = (2 : ℝ) ^ (8 : ℕ) by norm_num, par_logb_two_pow_nat]; norm_num
    rw [Real.logb_mul (by norm_num) (by positivity), h256]
    have hlu := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) huw_le_x
    linarith
  have hE_le : ((parDepthExp ws : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((7 / 12 : ℝ) * x) := by
    have hnat : parDepthExp ws ≤ (256 * uw) ^ (2 * L + 4) := parDepthExp_one_adaptive_le L
    have hcast : ((parDepthExp ws : ℕ) : ℝ) ≤ (256 * (uw : ℝ)) ^ (2 * L + 4) := by
      exact_mod_cast hnat
    have heq : (256 * (uw : ℝ)) ^ (2 * L + 4) =
        (2 : ℝ) ^ (((2 * L + 4 : ℕ) : ℝ) * Real.logb 2 (256 * (uw : ℝ))) := by
      rw [mul_comm ((2 * L + 4 : ℕ) : ℝ), Real.rpow_mul (by norm_num),
        Real.rpow_logb (by norm_num) (by norm_num) (by positivity), Real.rpow_natCast]
    have hexp : ((2 * L + 4 : ℕ) : ℝ) * Real.logb 2 (256 * (uw : ℝ)) ≤ (7 / 12 : ℝ) * x := by
      have hlog_nn : 0 ≤ Real.logb 2 (256 * (uw : ℝ)) :=
        Real.logb_nonneg (by norm_num) (by
          have : (3 : ℝ) ≤ (uw : ℝ) := by exact_mod_cast huw_ge3
          linarith)
      have h2L4 : ((2 * L + 4 : ℕ) : ℝ) ≤ (8 / 3 : ℝ) * (uw : ℝ) := by
        have h3 : (3 : ℝ) ≤ (L : ℝ) + 1 := by exact_mod_cast huw_ge3
        have huw_eq : (uw : ℝ) = (L : ℝ) + 1 := by dsimp [uw]; push_cast; ring
        push_cast; linarith
      calc ((2 * L + 4 : ℕ) : ℝ) * Real.logb 2 (256 * (uw : ℝ))
          ≤ ((8 / 3 : ℝ) * ((3 / 32 : ℝ) * (x / Real.logb 2 x))) * ((7 / 3 : ℝ) * Real.logb 2 x) :=
            mul_le_mul (le_trans h2L4 (mul_le_mul_of_nonneg_left huw_le (by norm_num)))
              hlog256uw hlog_nn (by positivity)
        _ = (7 / 12 : ℝ) * x := by field_simp [hlogxpos.ne']; ring
    calc ((parDepthExp ws : ℕ) : ℝ)
        ≤ (2 : ℝ) ^ (((2 * L + 4 : ℕ) : ℝ) * Real.logb 2 (256 * (uw : ℝ))) := heq ▸ hcast
      _ ≤ (2 : ℝ) ^ ((7 / 12 : ℝ) * x) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
  have hsum_eq : ws.sum = uw := by simp [ws, uw]; omega
  let β₁ : ℕ := 1000000 * 21 ^ ws.sum * (2 * T_int)
  let β : ℕ := max β₁ W_eff
  have hβ₁_ge : 1000000 ≤ β₁ := by
    have h1 : 1 ≤ 21 ^ ws.sum := Nat.one_le_pow _ _ (by norm_num)
    calc 1000000 = 1000000 * 1 * 1 := by ring
      _ ≤ 1000000 * 21 ^ ws.sum * (2 * T_int) := Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) (by omega)
  have hβ1 : 1000000 ≤ β := le_trans hβ₁_ge (le_max_left _ _)
  have hlogβ₁ : Real.logb 2 (β₁ : ℝ) ≤ x := by
    have hβ₁_pow : β₁ ≤ 2 ^ (20 + 6 * uw) := by
      have ha : 1000000 ≤ 2 ^ 20 := by norm_num
      have hb : 21 ^ ws.sum ≤ 2 ^ (5 * uw) := by
        rw [hsum_eq]
        calc 21 ^ uw ≤ (2 ^ 5) ^ uw := Nat.pow_le_pow_left (by norm_num) _
          _ = 2 ^ (5 * uw) := by rw [← pow_mul]
      have hc : 2 * T_int ≤ 2 ^ uw :=
        le_trans (par_nat_le_two_pow L) (Nat.pow_le_pow_right (by norm_num) (by dsimp [uw]; omega))
      calc β₁ ≤ 2 ^ 20 * 2 ^ (5 * uw) * 2 ^ uw := Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc
        _ = 2 ^ (20 + 6 * uw) := by rw [← pow_add, ← pow_add]; congr 1; ring
    have h1 : Real.logb 2 (β₁ : ℝ) ≤ ((20 + 6 * uw : ℕ) : ℝ) := by
      calc Real.logb 2 (β₁ : ℝ)
          ≤ Real.logb 2 ((2 : ℝ) ^ (20 + 6 * uw)) :=
            Real.logb_le_logb_of_le (by norm_num) (by positivity) (by exact_mod_cast hβ₁_pow)
        _ = ((20 + 6 * uw : ℕ) : ℝ) := par_logb_two_pow_nat _
    have h2 : (uw : ℝ) ≤ x / 64 := by
      refine le_trans huw_le ?_
      have : x / Real.logb 2 x ≤ x / 6 := div_le_div_of_nonneg_left hxpos.le (by norm_num) hlogx6
      linarith
    push_cast at h1; linarith
  have hElogβ : ((parDepthExp ws : ℕ) : ℝ) * Real.logb 2 (β : ℝ) ≤
      (1 / 4 : ℝ) * min (Real.logb 2 (N : ℝ)) H := by
    rw [← hmin_eq]
    exact par_E_mul_log_beta_le_quarter hx64 h2R_x hE_le (Nat.cast_nonneg _)
      (by omega) (by omega) hlogβ₁
  have hβpos : (0 : ℝ) < (β : ℝ) := by positivity
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hβE_eq : ((β ^ parDepthExp ws : ℕ) : ℝ) =
      (2 : ℝ) ^ (((parDepthExp ws : ℕ) : ℝ) * Real.logb 2 (β : ℝ)) := by
    push_cast
    rw [mul_comm ((parDepthExp ws : ℕ) : ℝ), Real.rpow_mul (by norm_num),
      Real.rpow_logb (by norm_num) (by norm_num) hβpos, Real.rpow_natCast]
  have hβE_le_sqrtN : ((β ^ parDepthExp ws : ℕ) : ℝ) ≤ Real.sqrt (N : ℝ) := by
    rw [hβE_eq, Real.sqrt_eq_rpow]
    have hN_half : (N : ℝ) ^ (1 / 2 : ℝ) = (2 : ℝ) ^ ((1 / 2 : ℝ) * Real.logb 2 (N : ℝ)) := by
      rw [mul_comm (1 / 2 : ℝ), Real.rpow_mul (by norm_num),
        Real.rpow_logb (by norm_num) (by norm_num) hNpos]
    rw [hN_half]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hlogN_nn : 0 ≤ Real.logb 2 (N : ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ N by omega))
    have hmin_le := min_le_left (Real.logb 2 (N : ℝ)) H
    linarith
  have hβN : β ^ parDepthExp ws ≤ N := by
    have hsq_le : Real.sqrt (N : ℝ) ≤ (N : ℝ) := by
      have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
      have hN2 : (N : ℝ) ≤ (N : ℝ) ^ 2 := by
        simpa [one_mul, sq] using mul_le_mul_of_nonneg_right h1 hNpos.le
      exact (Real.sqrt_le_left hNpos.le).mpr hN2
    exact_mod_cast le_trans hβE_le_sqrtN hsq_le
  have hMram_le : (M_ram : ℝ) ≤ (N : ℝ) / (β : ℝ) ^ parDExp ws := by
    have hd_le : (β : ℝ) ^ parDExp ws ≤ (β : ℝ) ^ parDepthExp ws :=
      pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ β by omega)) (parDExp_le_parDepthExp ws)
    have hsq_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
    have hdiv : Real.sqrt (N : ℝ) = (N : ℝ) / Real.sqrt (N : ℝ) := by
      rw [eq_div_iff hsq_pos.ne', Real.mul_self_sqrt hNpos.le]
    calc (M_ram : ℝ) ≤ Real.sqrt (N : ℝ) := hMram
      _ = (N : ℝ) / Real.sqrt (N : ℝ) := hdiv
      _ ≤ (N : ℝ) / (β : ℝ) ^ parDepthExp ws :=
          div_le_div_of_nonneg_left hNpos.le (by positivity) (by exact_mod_cast hβE_le_sqrtN)
      _ ≤ (N : ℝ) / (β : ℝ) ^ parDExp ws :=
          div_le_div_of_nonneg_left hNpos.le (by positivity) hd_le
  have hClog : ((ws.sum : ℕ) : ℝ) * Real.logb 2 (C : ℝ) ≤ (3 / 16 : ℝ) * H := by
    have hmaxC_pos : (0 : ℝ) < max (Real.logb 2 (C : ℝ)) 1 :=
      lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hRmul : R_space * max (Real.logb 2 (C : ℝ)) 1 = H := div_mul_cancel₀ _ hmaxC_pos.ne'
    have huw3 : ((ws.sum : ℕ) : ℝ) ≤ (3 / 16 : ℝ) * R_space := by
      rw [hsum_eq]; dsimp [uw, L]; push_cast; linarith
    have h2 : ((ws.sum : ℕ) : ℝ) * max (Real.logb 2 (C : ℝ)) 1 ≤ (3 / 16 : ℝ) * H := by
      have := mul_le_mul_of_nonneg_right huw3 hmaxC_pos.le
      rw [mul_assoc, hRmul] at this; linarith
    have hleC : Real.logb 2 (C : ℝ) ≤ max (Real.logb 2 (C : ℝ)) 1 := le_max_left _ _
    have hws_nn : (0 : ℝ) ≤ ((ws.sum : ℕ) : ℝ) := Nat.cast_nonneg _
    exact le_trans (mul_le_mul_of_nonneg_left hleC hws_nn) h2
  have hβU : (N : ℝ) * (C : ℝ) ^ ws.sum * (1 + δ * (2 : ℝ) ^ u / (N : ℝ)) *
      (β : ℝ) ^ parDepthExp ws ≤ (2 : ℝ) ^ u := by
    have hCpos : (0 : ℝ) < (C : ℝ) := by positivity
    have hC_eq : (C : ℝ) ^ ws.sum = (2 : ℝ) ^ (((ws.sum : ℕ) : ℝ) * Real.logb 2 (C : ℝ)) := by
      rw [mul_comm ((ws.sum : ℕ) : ℝ), Real.rpow_mul (by norm_num),
        Real.rpow_logb (by norm_num) (by norm_num) hCpos, Real.rpow_natCast]
    have hNΛ := par_decHeadroom_mul_le (show 1 ≤ N by omega) (u := u) hδ0
    have hElogH : ((parDepthExp ws : ℕ) : ℝ) * Real.logb 2 (β : ℝ) ≤ (1 / 4 : ℝ) * H :=
      le_trans hElogβ (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num))
    have hH_nn : 0 ≤ H := by
      have : (0 : ℝ) ≤ min (Real.logb 2 (N : ℝ)) H := by
        rw [← hmin_eq]; exact mul_nonneg hReff_pos.le hmaxW_pos.le
      exact le_trans this (min_le_right _ _)
    calc (N : ℝ) * (C : ℝ) ^ ws.sum * (1 + δ * (2 : ℝ) ^ u / (N : ℝ)) * (β : ℝ) ^ parDepthExp ws
        = ((N : ℝ) * (1 + δ * (2 : ℝ) ^ u / (N : ℝ))) *
            ((C : ℝ) ^ ws.sum * ((β ^ parDepthExp ws : ℕ) : ℝ)) := by push_cast; ring
      _ ≤ (2 : ℝ) ^ ((u : ℝ) - H) *
            ((2 : ℝ) ^ (((ws.sum : ℕ) : ℝ) * Real.logb 2 (C : ℝ)) *
              (2 : ℝ) ^ (((parDepthExp ws : ℕ) : ℝ) * Real.logb 2 (β : ℝ))) := by
          rw [← hC_eq, ← hβE_eq]
          exact mul_le_mul_of_nonneg_right hNΛ (by positivity)
      _ = (2 : ℝ) ^ (((u : ℝ) - H) +
            (((ws.sum : ℕ) : ℝ) * Real.logb 2 (C : ℝ) +
              ((parDepthExp ws : ℕ) : ℝ) * Real.logb 2 (β : ℝ))) := by
          rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
      _ ≤ (2 : ℝ) ^ (u : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = (2 : ℝ) ^ u := Real.rpow_natCast 2 u
  obtain ⟨seq, hval, hdf, hlo, hhi, hbad⟩ :=
    par_symmetric_amortized_lower_bound_oneAdaptive N u bCell W_eff C 1 T_int β M_ram δ
      hN hC1 hTint1 hδ0 hβ1 hW24 (bCell_le_effWidth bCell (C * N))
      (two_mul_clog_le_effWidth bCell (C * N)) (le_max_right _ _) (le_max_left _ _)
      hMram_le hβN hβU (embedParIOStructure hSC D)
      (fun c x => embedParIOTree_readRounds hSC _ (hRounds c x))
      (fun c x => embedParIOTree_round1Width hSC _ (hWidth1 c x))
      (padIOMem hSC M_init) c_init
  rw [correctlyExecutesParIODeltaAMQWithinAmortizedFrom_embedParIOStructure] at hbad
  have hok := hD seq hval hdf hlo hhi
  exact hbad ⟨hok.1, le_trans hok.2 (mul_le_mul_of_nonneg_right (Nat.le_ceil T) (Nat.cast_nonneg _))⟩

/-! ## 6. Theorem 9(c): Worst-Case Trade-Off & Randomized Amortized `CleanKill` Trade-Off -/

private lemma par_thm9c_core_threshold
    (c : ℝ) (hc : 1 ≤ c) (η : ℝ) (hη : 0 < η) (ws : List ℕ) (hws : 1 ≤ ws.sum) :
    ∃ N₀ : ℕ, 16 ≤ N₀ ∧
      ∀ (N : ℕ), N₀ ≤ N →
        ∀ (u bCell S M_ram K : ℕ) (T : ℝ),
          Nat.ceil ((c * (ws.sum : ℝ) + η) * Real.logb 2 (N : ℝ)) ≤ u →
          1 ≤ bCell →
          (bCell : ℝ) ≤ (N : ℝ) ^ (min 1 η / (4 * (parDepthExp ws : ℝ))) →
          1 ≤ S →
          (S : ℝ) ≤ (N : ℝ) ^ c →
          (M_ram : ℝ) ≤ Real.sqrt (N : ℝ) →
          1 ≤ K →
          1 ≤ T →
          ∀ (D : Fin K → ParMembershipStructure u bCell S M_ram)
            (M_init : Fin K → Mem bCell S) (c_init : Fin K → Fin (2 ^ M_ram)),
            (∀ ks : List (Fin (2 ^ u)), ks.Nodup → ks.length ≤ N →
              ∃ i : Fin K, IsParIOGoodOnInserts (D i) (M_init i) (c_init i) ws 0
                (Nat.floor (T * (N : ℝ))) ks) →
            (N : ℝ) ^ (min 1 η / (8 * (parDepthExp ws : ℝ))) < (K : ℝ) * T := by
  set E : ℕ := parDepthExp ws
  set s : ℕ := ws.sum
  have hE_ge10 : 10 ≤ E := by
    have := ws_sum_le_parDepthExp ws
    have h0 : 10 ≤ parDepthExp ws := by
      -- `parEMax ws 0 1 0 0 ≥ 10` for all `ws`.
      have hgen : ∀ (l : List ℕ) (a b c lam : ℕ), 10 ≤ parEMax l a b c lam := by
        intro l
        induction l with
        | nil => intro a b c lam; simp
        | cons w rest ih =>
            induction w with
            | zero => intro a b c lam; simpa using ih a b c lam
            | succ w₁ _ =>
                intro a b c lam
                have := parEStep_le_parEMax w₁ rest a b c lam
                unfold parEStep at this; omega
      exact hgen ws 0 1 0 0
    exact h0
  have hE_pos : (0 : ℝ) < (E : ℝ) := by positivity
  set α : ℝ := min 1 η
  have hα_pos : 0 < α := lt_min zero_lt_one hη
  have hα_le1 : α ≤ 1 := min_le_left 1 η
  have hα_leη : α ≤ η := min_le_right 1 η
  set exp8 : ℝ := α / (8 * (E : ℝ))
  set exp4 : ℝ := α / (4 * (E : ℝ))
  have hexp8_pos : 0 < exp8 := by positivity
  have hexp4_pos : 0 < exp4 := by positivity
  have hev_const : ∀ᶠ N : ℕ in Filter.atTop,
      (2 * 1000000 * (21 : ℝ) ^ s) ≤ (N : ℝ) ^ exp8 := by
    have htop := (tendsto_rpow_atTop hexp8_pos).comp tendsto_natCast_atTop_atTop
    exact Filter.tendsto_atTop.mp htop (2 * 1000000 * (21 : ℝ) ^ s)
  have hev_24 : ∀ᶠ N : ℕ in Filter.atTop, (24 : ℝ) ≤ (N : ℝ) ^ exp4 := by
    have htop := (tendsto_rpow_atTop hexp4_pos).comp tendsto_natCast_atTop_atTop
    exact Filter.tendsto_atTop.mp htop 24
  have hev_58 : ∀ᶠ N : ℕ in Filter.atTop, (2 : ℝ) ^ s ≤ (N : ℝ) ^ ((5 / 8 : ℝ) * α) := by
    have htop := (tendsto_rpow_atTop (by positivity : (0 : ℝ) < (5 / 8 : ℝ) * α)).comp tendsto_natCast_atTop_atTop
    exact Filter.tendsto_atTop.mp htop ((2 : ℝ) ^ s)
  have hev_log_div : ∀ᶠ N : ℕ in Filter.atTop,
      (2 * (Nat.clog 2 (2 * N ^ (Nat.ceil c + 1) + 1) : ℝ)) ≤ (N : ℝ) ^ exp4 := by
    have hlim : Filter.Tendsto (fun x : ℝ => Real.log x / x ^ exp4) Filter.atTop (nhds 0) :=
      (isLittleO_log_rpow_atTop hexp4_pos).tendsto_div_nhds_zero
    have hcomp : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ) / (N : ℝ) ^ exp4) Filter.atTop (nhds 0) :=
      hlim.comp tendsto_natCast_atTop_atTop
    set mc : ℕ := Nat.ceil c + 1
    set Clog : ℝ := (2 * (mc : ℝ) + 4) / Real.log 2
    have hClog_pos : 0 < Clog := by positivity
    have hlt := (tendsto_order.mp hcomp).2 (1 / (2 * Clog)) (by positivity)
    filter_upwards [Filter.eventually_ge_atTop 16, hlt] with N hN hdiv
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    have hlogN4 : (4 : ℝ) ≤ Real.logb 2 (N : ℝ) := by
      calc (4 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (4 : ℕ)) := (par_logb_two_pow_nat 4).symm
        _ ≤ Real.logb 2 (N : ℝ) :=
            Real.logb_le_logb_of_le (by norm_num) (by positivity) (by norm_num; exact_mod_cast hN)
    have hclog_le : (Nat.clog 2 (2 * N ^ mc + 1) : ℝ) ≤ ((mc : ℝ) + 2) * Real.logb 2 (N : ℝ) := by
      set m : ℕ := Nat.ceil ((mc : ℝ) * Real.logb 2 (N : ℝ))
      have h1 : (2 * N ^ mc + 1 : ℕ) ≤ 2 ^ (m + 2) := by
        have hN_pow : ((N ^ mc : ℕ) : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) := by
          push_cast
          have hN_rpow : (N : ℝ) = (2 : ℝ) ^ (Real.logb 2 (N : ℝ)) :=
            (Real.rpow_logb (by norm_num) (by norm_num) hNpos).symm
          conv_lhs => rw [hN_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          rw [← Real.rpow_natCast, mul_comm (Real.logb 2 (N : ℝ))]
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
        have hnat : N ^ mc ≤ 2 ^ m := by exact_mod_cast hN_pow
        have h2p : 1 ≤ 2 ^ m := Nat.one_le_pow _ _ (by norm_num)
        have h4 : 2 ^ (m + 2) = 4 * 2 ^ m := by rw [pow_add]; ring
        omega
      have hcl := (Nat.clog_le_iff_le_pow (by norm_num)).mpr h1
      have hclR : (Nat.clog 2 (2 * N ^ mc + 1) : ℝ) ≤ (m : ℝ) + 2 := by exact_mod_cast hcl
      have hceil_lt := Nat.ceil_lt_add_one (by positivity : 0 ≤ (mc : ℝ) * Real.logb 2 (N : ℝ))
      linarith
    have h2clog : 2 * (Nat.clog 2 (2 * N ^ mc + 1) : ℝ) ≤ Clog * Real.log (N : ℝ) := by
      have hlogb_eq : Real.logb 2 (N : ℝ) = Real.log (N : ℝ) / Real.log 2 := rfl
      calc 2 * (Nat.clog 2 (2 * N ^ mc + 1) : ℝ)
          ≤ 2 * (((mc : ℝ) + 2) * Real.logb 2 (N : ℝ)) := by linarith
        _ = Clog * Real.log (N : ℝ) := by dsimp [Clog]; rw [hlogb_eq]; ring
    have hmul := (div_lt_iff₀ (Real.rpow_pos_of_pos hNpos exp4)).mp hdiv
    have hmul2 := mul_le_mul_of_nonneg_left hmul.le hClog_pos.le
    have hhalf : Clog * (1 / (2 * Clog) * (N : ℝ) ^ exp4) = (1 / 2 : ℝ) * (N : ℝ) ^ exp4 := by
      field_simp [hClog_pos.ne']
    have hrpow_nn : 0 ≤ (N : ℝ) ^ exp4 := Real.rpow_nonneg hNpos.le exp4
    linarith
  have hev_34 : ∀ᶠ N : ℕ in Filter.atTop,
      Real.logb 2 (N : ℝ) + 1 + Real.sqrt (N : ℝ) ≤ (N : ℝ) ^ (3 / 4 : ℝ) := by
    have hlim : Filter.Tendsto (fun x : ℝ => Real.log x / x ^ (1 / 4 : ℝ)) Filter.atTop (nhds 0) :=
      (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).tendsto_div_nhds_zero
    have hcomp := hlim.comp tendsto_natCast_atTop_atTop
    have hlt := (tendsto_order.mp hcomp).2 (Real.log 2 / 4) (by positivity)
    filter_upwards [Filter.eventually_ge_atTop 256, hlt] with N hN hdiv
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    have hN14 : (4 : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
      have h256 : (256 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have h1 := Real.rpow_le_rpow (by norm_num) h256 (by norm_num : (0 : ℝ) ≤ 1 / 4)
      have h4 : (256 : ℝ) ^ (1 / 4 : ℝ) = 4 := by
        rw [show (256 : ℝ) = (4 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num)]; norm_num
      linarith
    have hsqrt_le : Real.sqrt (N : ℝ) ≤ (1 / 4 : ℝ) * (N : ℝ) ^ (3 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      have hsplit : (N : ℝ) ^ (3 / 4 : ℝ) = (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_add hNpos]; norm_num
      rw [hsplit]
      have hnn : 0 ≤ (N : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_nonneg hNpos.le _
      have hm := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ (1 / 4 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) by linarith) hnn
      linarith
    have hlog_le : Real.logb 2 (N : ℝ) ≤ (1 / 4 : ℝ) * (N : ℝ) ^ (3 / 4 : ℝ) := by
      have hmul := (div_lt_iff₀ (Real.rpow_pos_of_pos hNpos (1 / 4 : ℝ))).mp hdiv
      have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hb : Real.logb 2 (N : ℝ) ≤ (1 / 4 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) := by
        rw [Real.logb, div_le_iff₀ hlog2pos]; linarith
      have hpow : (N : ℝ) ^ (1 / 4 : ℝ) ≤ (N : ℝ) ^ (3 / 4 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ N by omega)) (by norm_num)
      linarith
    have h1_le : (1 : ℝ) ≤ (1 / 4 : ℝ) * (N : ℝ) ^ (3 / 4 : ℝ) := by
      have hpow : (N : ℝ) ^ (1 / 4 : ℝ) ≤ (N : ℝ) ^ (3 / 4 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ N by omega)) (by norm_num)
      linarith
    linarith
  have hevAll := (((((Filter.eventually_ge_atTop 16).and hev_const).and hev_24).and hev_58).and hev_log_div).and hev_34
  rw [Filter.eventually_atTop] at hevAll
  obtain ⟨N₀, hN₀⟩ := hevAll
  refine ⟨max 16 N₀, le_max_left 16 N₀, ?_⟩
  intro N hN u bCell S M_ram K T hu_ge hb1 hb_hi hS1 hS_hi hMram hK hT D M_init c_init hGood
  obtain ⟨⟨⟨⟨⟨hN16, hN_exp8⟩, hN_24⟩, hN_58⟩, hN_clog⟩, hN_34⟩ := hN₀ N (le_trans (le_max_right _ _) hN)
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  by_contra hKT_not
  push Not at hKT_not
  have hK_le_exp8 : (K : ℝ) ≤ (N : ℝ) ^ exp8 := by
    calc (K : ℝ) = (K : ℝ) * 1 := (mul_one _).symm
      _ ≤ (K : ℝ) * T := mul_le_mul_of_nonneg_left hT (Nat.cast_nonneg K)
      _ ≤ (N : ℝ) ^ exp8 := hKT_not
  have hK_le_N : (K : ℝ) ≤ (N : ℝ) := by
    have hexp_le1 : exp8 ≤ 1 := by
      have hE10 : (10 : ℝ) ≤ (E : ℝ) := by exact_mod_cast hE_ge10
      dsimp [exp8]; rw [div_le_one (by positivity)]; linarith
    calc (K : ℝ) ≤ (N : ℝ) ^ exp8 := hK_le_exp8
      _ ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 hexp_le1
      _ = (N : ℝ) := Real.rpow_one _
  set C₀ : ℕ := max 1 (Nat.ceil ((S : ℝ) / (N : ℝ)))
  have hC₀1 : 1 ≤ C₀ := le_max_left 1 _
  have hSC₀ : S ≤ C₀ * N := par_ceil_div_le_mul (by omega)
  have hC₀_ub : (C₀ : ℝ) ≤ 2 * (N : ℝ) ^ (c - 1) := par_ceil_div_le_two_rpow (by omega) hc hS_hi
  set T' : ℕ := Nat.ceil ((K : ℝ) * T)
  have hKT_ge1 : (1 : ℝ) ≤ (K : ℝ) * T := by
    have hKR : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    have hKT := mul_le_mul_of_nonneg_left hT (Nat.cast_nonneg K)
    linarith
  have hT'1 : 1 ≤ T' := Nat.ceil_pos.mpr (by linarith)
  have hT'_le : (T' : ℝ) ≤ 2 * ((K : ℝ) * T) := by
    have hlt := Nat.ceil_lt_add_one (by linarith : 0 ≤ (K : ℝ) * T); linarith
  have hKB : K * Nat.floor (T * (N : ℝ)) ≤ T' * N := by
    have hr : ((K * Nat.floor (T * (N : ℝ)) : ℕ) : ℝ) ≤ ((T' * N : ℕ) : ℝ) := by
      push_cast
      have hfl : (Nat.floor (T * (N : ℝ)) : ℝ) ≤ T * (N : ℝ) := Nat.floor_le (by positivity)
      have hcl : (K : ℝ) * T ≤ (T' : ℝ) := Nat.le_ceil _
      calc (K : ℝ) * (Nat.floor (T * (N : ℝ)) : ℝ)
          ≤ (K : ℝ) * (T * (N : ℝ)) := mul_le_mul_of_nonneg_left hfl (Nat.cast_nonneg K)
        _ = ((K : ℝ) * T) * (N : ℝ) := by ring
        _ ≤ (T' : ℝ) * (N : ℝ) := mul_le_mul_of_nonneg_right hcl hNpos.le
    exact_mod_cast hr
  set W_cat : ℕ := effWidth bCell ((K * C₀) * N)
  have hKC₀N_le : (K * C₀) * N + 1 ≤ 2 * N ^ (Nat.ceil c + 1) + 1 := by
    have hr : (((K * C₀) * N : ℕ) : ℝ) ≤ ((2 * N ^ (Nat.ceil c + 1) : ℕ) : ℝ) := by
      push_cast
      have h1 : (K : ℝ) * (C₀ : ℝ) * (N : ℝ) ≤ (N : ℝ) * (2 * (N : ℝ) ^ (c - 1)) * (N : ℝ) := by
        gcongr
      have h2 : (N : ℝ) * (2 * (N : ℝ) ^ (c - 1)) * (N : ℝ) = 2 * (N : ℝ) ^ (c + 1) := by
        have : (N : ℝ) * (N : ℝ) ^ (c - 1) * (N : ℝ) = (N : ℝ) ^ (c + 1) := by
          calc (N : ℝ) * (N : ℝ) ^ (c - 1) * (N : ℝ)
              = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (c - 1) * (N : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
            _ = (N : ℝ) ^ (c + 1) := by rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos]; congr 1; ring
        linarith
      have h3 : (N : ℝ) ^ (c + 1) ≤ (N : ℝ) ^ ((Nat.ceil c + 1 : ℕ) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hN1 (by push_cast; linarith [Nat.le_ceil c])
      rw [Real.rpow_natCast] at h3; linarith
    have hnat : (K * C₀) * N ≤ 2 * N ^ (Nat.ceil c + 1) := by exact_mod_cast hr
    omega
  have hW_cat_le : (W_cat : ℝ) ≤ (N : ℝ) ^ exp4 := by
    have hclog_mono := Nat.clog_mono_right 2 hKC₀N_le
    have hW_def : (W_cat : ℝ) =
        max (24 : ℝ) (max (bCell : ℝ) (2 * (Nat.clog 2 ((K * C₀) * N + 1) : ℝ))) := by
      dsimp [W_cat, effWidth]; push_cast; rfl
    rw [hW_def]
    refine max_le hN_24 (max_le hb_hi ?_)
    have hcm : (Nat.clog 2 ((K * C₀) * N + 1) : ℝ) ≤ (Nat.clog 2 (2 * N ^ (Nat.ceil c + 1) + 1) : ℝ) := by
      exact_mod_cast hclog_mono
    linarith
  let β₁ : ℕ := 1000000 * 21 ^ s * T'
  let β : ℕ := max β₁ W_cat
  have hβ1 : 1000000 ≤ β := by
    have h1 : 1 ≤ 21 ^ s := Nat.one_le_pow s 21 (by norm_num)
    have h2 : 1000000 ≤ β₁ := by
      calc 1000000 = 1000000 * 1 * 1 := by ring
        _ ≤ 1000000 * 21 ^ s * T' := Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) hT'1
    exact le_trans h2 (le_max_left _ _)
  have hβ_le_exp4 : (β : ℝ) ≤ (N : ℝ) ^ exp4 := by
    have hβ₁_le : (β₁ : ℝ) ≤ (N : ℝ) ^ exp4 := by
      have hsq : (N : ℝ) ^ exp8 * (N : ℝ) ^ exp8 = (N : ℝ) ^ exp4 := by
        rw [← Real.rpow_add hNpos]; congr 1; dsimp [exp8, exp4]; ring
      have hprod : (β₁ : ℝ) ≤ (2 * 1000000 * (21 : ℝ) ^ s) * ((K : ℝ) * T) := by
        have h21nn : (0 : ℝ) ≤ 1000000 * (21 : ℝ) ^ s := by positivity
        calc (β₁ : ℝ) = (1000000 * (21 : ℝ) ^ s) * (T' : ℝ) := by dsimp [β₁]; push_cast; ring
          _ ≤ (1000000 * (21 : ℝ) ^ s) * (2 * ((K : ℝ) * T)) := mul_le_mul_of_nonneg_left hT'_le h21nn
          _ = (2 * 1000000 * (21 : ℝ) ^ s) * ((K : ℝ) * T) := by ring
      have hm := mul_le_mul hN_exp8 hKT_not (by positivity) (by positivity)
      linarith
    have hβ_def : (β : ℝ) = max (β₁ : ℝ) (W_cat : ℝ) := by dsimp [β]; push_cast; rfl
    rw [hβ_def]; exact max_le hβ₁_le hW_cat_le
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
  have hB_cat : ((Nat.clog 2 K + M_ram : ℕ) : ℝ) ≤ (N : ℝ) / (β : ℝ) ^ parDExp ws := by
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
      rw [eq_div_iff (by positivity : (N : ℝ) ^ (1 / 4 : ℝ) ≠ 0), ← Real.rpow_add hNpos]; norm_num
    have hβ1R : (1 : ℝ) ≤ (β : ℝ) := by exact_mod_cast (show 1 ≤ β by omega)
    have hd_le : (β : ℝ) ^ parDExp ws ≤ (β : ℝ) ^ E :=
      pow_le_pow_right₀ hβ1R (parDExp_le_parDepthExp ws)
    push_cast
    calc (Nat.clog 2 K : ℝ) + (M_ram : ℝ)
        ≤ Real.logb 2 (N : ℝ) + 1 + Real.sqrt (N : ℝ) := by linarith
      _ ≤ (N : ℝ) ^ (3 / 4 : ℝ) := hN_34
      _ = (N : ℝ) / (N : ℝ) ^ (1 / 4 : ℝ) := hN34_eq
      _ ≤ (N : ℝ) / (β : ℝ) ^ E := div_le_div_of_nonneg_left hNpos.le (by positivity) hβE_le_N14
      _ ≤ (N : ℝ) / (β : ℝ) ^ parDExp ws := div_le_div_of_nonneg_left hNpos.le (by positivity) hd_le
  have hK_pow_s : (K : ℝ) ^ s ≤ (N : ℝ) ^ (α / 8) := by
    have hs_le_E : (s : ℝ) ≤ (E : ℝ) := by exact_mod_cast ws_sum_le_parDepthExp ws
    have hexp_le : exp8 * (s : ℝ) ≤ α / 8 := by
      dsimp [exp8]
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      have hmul := mul_le_mul_of_nonneg_left hs_le_E (by positivity : (0 : ℝ) ≤ 8 * α)
      linarith
    calc (K : ℝ) ^ s
        ≤ ((N : ℝ) ^ exp8) ^ s := pow_le_pow_left₀ (by positivity) hK_le_exp8 s
      _ = (N : ℝ) ^ (exp8 * (s : ℝ)) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
      _ ≤ (N : ℝ) ^ (α / 8) := Real.rpow_le_rpow_of_exponent_le hN1 hexp_le
  have hC₀_pow_s : (C₀ : ℝ) ^ s ≤ (2 : ℝ) ^ s * (N : ℝ) ^ ((c - 1) * (s : ℝ)) := by
    calc (C₀ : ℝ) ^ s
        ≤ (2 * (N : ℝ) ^ (c - 1)) ^ s := pow_le_pow_left₀ (by positivity) hC₀_ub s
      _ = (2 : ℝ) ^ s * ((N : ℝ) ^ (c - 1)) ^ s := mul_pow _ _ _
      _ = (2 : ℝ) ^ s * (N : ℝ) ^ ((c - 1) * (s : ℝ)) := by
          rw [← Real.rpow_natCast ((N : ℝ) ^ (c - 1)), ← Real.rpow_mul hNpos.le]
  have h2u_ge : (N : ℝ) ^ (c * (s : ℝ) + η) ≤ (2 : ℝ) ^ u := by
    have h1 : (N : ℝ) ^ (c * (s : ℝ) + η) =
        (2 : ℝ) ^ ((c * (s : ℝ) + η) * Real.logb 2 (N : ℝ)) := by
      rw [mul_comm (c * (s : ℝ) + η), Real.rpow_mul (by norm_num),
        Real.rpow_logb (by norm_num) (by norm_num) hNpos]
    have huR : (c * (s : ℝ) + η) * Real.logb 2 (N : ℝ) ≤ (u : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast hu_ge)
    rw [h1, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) huR
  have hβU : (N : ℝ) * ((K * C₀ : ℕ) : ℝ) ^ s * (1 + (0 : ℝ) * (2 : ℝ) ^ u / (N : ℝ)) *
      (β : ℝ) ^ E ≤ (2 : ℝ) ^ u := by
    simp only [zero_mul, zero_div, add_zero, mul_one]
    have hKC : ((K * C₀ : ℕ) : ℝ) ^ s = (K : ℝ) ^ s * (C₀ : ℝ) ^ s := by
      push_cast; exact mul_pow _ _ _
    rw [hKC]
    have h1 : (N : ℝ) * ((K : ℝ) ^ s * (C₀ : ℝ) ^ s) * (β : ℝ) ^ E ≤
        (N : ℝ) * ((N : ℝ) ^ (α / 8) * ((2 : ℝ) ^ s * (N : ℝ) ^ ((c - 1) * (s : ℝ)))) *
          (N : ℝ) ^ (α / 4) := by gcongr
    have h2 : (N : ℝ) * ((N : ℝ) ^ (α / 8) * ((2 : ℝ) ^ s * (N : ℝ) ^ ((c - 1) * (s : ℝ)))) *
        (N : ℝ) ^ (α / 4) ≤ (N : ℝ) ^ (c * (s : ℝ) + η) := by
      have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hws
      have hcomb : (N : ℝ) * ((N : ℝ) ^ (α / 8) * ((2 : ℝ) ^ s * (N : ℝ) ^ ((c - 1) * (s : ℝ)))) *
          (N : ℝ) ^ (α / 4) =
          (2 : ℝ) ^ s * (N : ℝ) ^ (1 + (c - 1) * (s : ℝ) + (3 / 8 : ℝ) * α) := by
        have hNpow : (N : ℝ) * (N : ℝ) ^ (α / 8) * (N : ℝ) ^ ((c - 1) * (s : ℝ)) * (N : ℝ) ^ (α / 4) =
            (N : ℝ) ^ (1 + (c - 1) * (s : ℝ) + (3 / 8 : ℝ) * α) := by
          calc (N : ℝ) * (N : ℝ) ^ (α / 8) * (N : ℝ) ^ ((c - 1) * (s : ℝ)) * (N : ℝ) ^ (α / 4)
              = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (α / 8) * (N : ℝ) ^ ((c - 1) * (s : ℝ)) * (N : ℝ) ^ (α / 4) := by
                  rw [Real.rpow_one]
            _ = (N : ℝ) ^ (1 + (c - 1) * (s : ℝ) + (3 / 8 : ℝ) * α) := by
                  rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos, ← Real.rpow_add hNpos]; congr 1; ring
        rw [← hNpow]; ring
      rw [hcomb]
      calc (2 : ℝ) ^ s * (N : ℝ) ^ (1 + (c - 1) * (s : ℝ) + (3 / 8 : ℝ) * α)
          ≤ (N : ℝ) ^ ((5 / 8 : ℝ) * α) * (N : ℝ) ^ (1 + (c - 1) * (s : ℝ) + (3 / 8 : ℝ) * α) :=
            mul_le_mul_of_nonneg_right hN_58 (by positivity)
        _ = (N : ℝ) ^ (1 + (c - 1) * (s : ℝ) + α) := by rw [← Real.rpow_add hNpos]; congr 1; ring
        _ ≤ (N : ℝ) ^ (c * (s : ℝ) + η) :=
            Real.rpow_le_rpow_of_exponent_le hN1 (by
              have hcs : (c - 1) * (s : ℝ) = c * (s : ℝ) - (s : ℝ) := by ring
              linarith)
    exact le_trans (le_trans h1 h2) h2u_ge
  obtain ⟨ks, hnd, hlen, hno⟩ :=
    par_ensemble_io_cell_changes N u bCell W_cat K C₀ ws T' (Nat.floor (T * (N : ℝ))) β M_ram 0
      hN16 hK hC₀1 hT'1 le_rfl hβ1 (twentyfour_le_effWidth _ _) (bCell_le_effWidth _ _)
      (two_mul_clog_le_effWidth _ _) (le_max_right _ _) (le_max_left _ _) hKB hB_cat hβN hβU
      (fun i => embedParIOStructure hSC₀ (D i))
      (fun i => padIOMem hSC₀ (M_init i)) c_init
  obtain ⟨i, hi⟩ := hGood ks hnd hlen
  exact hno i (isParIOGoodOnInserts_embedParIOStructure hSC₀ (D i) (M_init i) (c_init i)
    ws 0 (Nat.floor (T * (N : ℝ))) ks hi)

/-- **Theorem 9(c)(1) (Worst-case round-profile `ws` Shannon-entropy lower bound):**
For any fixed round profile `ws` with `ws.sum ≥ 1`, `c ≥ 1`, `η > 0`, there exists `N₀(c, η, ws)`
(independent of `u, bCell, M_ram, Ω, μ`) such that every randomized exact `(u, bCell, S, M_ram)`
structure with `HasIORoundWidths ws` obeys
`H(μ) > (1 - γ) * (min(1, η) / (8 * parDepthExp ws) * log₂ N - log₂ T_cell)`. -/
theorem thm9c_worst_case_shannon_entropy
    (c : ℝ) (hc : 1 ≤ c) (η : ℝ) (hη : 0 < η) (ws : List ℕ) (hws : 1 ≤ ws.sum) :
    ∃ N₀ : ℕ, 16 ≤ N₀ ∧
      ∀ (N : ℕ), N₀ ≤ N →
        ∀ (u bCell S M_ram : ℕ) (T_cell γ : ℝ),
          Nat.ceil ((c * (ws.sum : ℝ) + η) * Real.logb 2 (N : ℝ)) ≤ u →
          1 ≤ bCell →
          (bCell : ℝ) ≤ (N : ℝ) ^ (min 1 η / (4 * (parDepthExp ws : ℝ))) →
          1 ≤ S →
          (S : ℝ) ≤ (N : ℝ) ^ c →
          (M_ram : ℝ) ≤ Real.sqrt (N : ℝ) →
          1 ≤ T_cell →
          0 ≤ γ →
          γ < 1 →
          ∀ {Ω : Type*} [Fintype Ω] [Nonempty Ω] (μ : Ω → ℝ),
            IsProbDist μ →
            ∀ (D : Ω → ParMembershipStructure u bCell S M_ram)
              (M_init : Ω → Mem bCell S) (c_init : Ω → Fin (2 ^ M_ram)),
              (∀ ks : List (Fin (2 ^ u)), ks.Nodup → ks.length ≤ N →
                1 - γ ≤ ∑ ω ∈ Finset.univ.filter (fun ω =>
                  IsParIOGoodOnInserts (D ω) (M_init ω) (c_init ω) ws 0
                    (Nat.floor (T_cell * (N : ℝ))) ks), μ ω) →
              (1 - γ) * (min 1 η / (8 * (parDepthExp ws : ℝ)) * Real.logb 2 (N : ℝ) -
                Real.logb 2 T_cell) < shannonEntropy μ := by
  obtain ⟨N₀, hN₀16, hCore⟩ := par_thm9c_core_threshold c hc η hη ws hws
  refine ⟨N₀, hN₀16, ?_⟩
  intro N hN u bCell S M_ram T_cell γ hu hb1 hb_hi hS1 hS_hi hMram hT hγ0 hγ1
    Ω _ _ μ hμ D M_init c_init hGood
  obtain ⟨hmass, hK1, hK_le⟩ := exists_heavy_subset_of_entropy hμ hγ0 hγ1
  set τ : ℝ := shannonEntropy μ / (1 - γ)
  set S_τ : Finset Ω := Finset.univ.filter fun ω => (2 : ℝ) ^ (-τ) ≤ μ ω
  let eqv : Fin S_τ.card ≃ S_τ := S_τ.equivFin.symm
  have hGood_ens : ∀ ks : List (Fin (2 ^ u)), ks.Nodup → ks.length ≤ N →
      ∃ i : Fin S_τ.card,
        IsParIOGoodOnInserts (D (eqv i).1) (M_init (eqv i).1) (c_init (eqv i).1) ws 0
          (Nat.floor (T_cell * (N : ℝ))) ks := by
    intro ks hnd hlen
    have hfail : ∑ ω ∈ Finset.univ.filter (fun ω =>
        ¬ IsParIOGoodOnInserts (D ω) (M_init ω) (c_init ω) ws 0
          (Nat.floor (T_cell * (N : ℝ))) ks), μ ω ≤ γ := by
      have hpart := Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun ω => IsParIOGoodOnInserts (D ω) (M_init ω) (c_init ω) ws 0
          (Nat.floor (T_cell * (N : ℝ))) ks) μ
      rw [hμ.2] at hpart; linarith [hGood ks hnd hlen]
    by_contra hnone; push Not at hnone
    have hsub : S_τ ⊆ Finset.univ.filter (fun ω =>
        ¬ IsParIOGoodOnInserts (D ω) (M_init ω) (c_init ω) ws 0
          (Nat.floor (T_cell * (N : ℝ))) ks) := by
      intro ω hω
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simpa using hnone (eqv.symm ⟨ω, hω⟩)
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun ω _ _ => hμ.1 ω)
    linarith
  have hKT_gt := hCore N hN u bCell S M_ram S_τ.card T_cell hu hb1 hb_hi hS1 hS_hi hMram
    hK1 hT (fun i => D (eqv i).1) (fun i => M_init (eqv i).1) (fun i => c_init (eqv i).1) hGood_ens
  have hNpos : (0 : ℝ) < (N : ℝ) := by have : 16 ≤ N := le_trans hN₀16 hN; positivity
  have hTpos : 0 < T_cell := by linarith
  have hlt : (N : ℝ) ^ (min 1 η / (8 * (parDepthExp ws : ℝ))) < (2 : ℝ) ^ τ * T_cell :=
    lt_of_lt_of_le hKT_gt (mul_le_mul_of_nonneg_right hK_le hTpos.le)
  have hlog := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity) hlt
  rw [Real.logb_rpow_eq_mul_logb_of_pos hNpos,
    Real.logb_mul (by positivity) hTpos.ne',
    Real.logb_rpow (by norm_num) (by norm_num)] at hlog
  have h1γ : 0 < 1 - γ := by linarith
  have hsub : min 1 η / (8 * (parDepthExp ws : ℝ)) * Real.logb 2 (N : ℝ) - Real.logb 2 T_cell <
      shannonEntropy μ / (1 - γ) := by dsimp [τ] at hlog; linarith
  have hmul := mul_lt_mul_of_pos_left hsub h1γ
  rwa [mul_div_cancel₀ _ h1γ.ne'] at hmul

/-- **Theorem 9(c)(1) (Sharp deterministic worst-case round-profile `ws` threshold):**
Taking `K = 1` gives `N ^ (min 1 η / (8 * parDepthExp ws)) < T_cell`, where `parDepthExp [d] ≤
(256 * (d + 1)) ^ (d + 2)` (exponentially smaller than adaptive `128 ^ (2 ^ d)`). -/
theorem thm9c_worst_case_deterministic_sharp
    (c : ℝ) (hc : 1 ≤ c) (η : ℝ) (hη : 0 < η) (ws : List ℕ) (hws : 1 ≤ ws.sum) :
    ∃ N₀ : ℕ, 16 ≤ N₀ ∧
      ∀ (N : ℕ), N₀ ≤ N →
        ∀ (u bCell S M_ram : ℕ) (T_cell : ℝ),
          Nat.ceil ((c * (ws.sum : ℝ) + η) * Real.logb 2 (N : ℝ)) ≤ u →
          1 ≤ bCell →
          (bCell : ℝ) ≤ (N : ℝ) ^ (min 1 η / (4 * (parDepthExp ws : ℝ))) →
          1 ≤ S →
          (S : ℝ) ≤ (N : ℝ) ^ c →
          (M_ram : ℝ) ≤ Real.sqrt (N : ℝ) →
          1 ≤ T_cell →
          ∀ (D : ParMembershipStructure u bCell S M_ram)
            (M_init : Mem bCell S) (c_init : Fin (2 ^ M_ram)),
            (∀ ks : List (Fin (2 ^ u)), ks.Nodup → ks.length ≤ N →
              IsParIOGoodOnInserts D M_init c_init ws 0 (Nat.floor (T_cell * (N : ℝ))) ks) →
            (N : ℝ) ^ (min 1 η / (8 * (parDepthExp ws : ℝ))) < T_cell := by
  obtain ⟨N₀, hN₀16, hCore⟩ := par_thm9c_core_threshold c hc η hη ws hws
  refine ⟨N₀, hN₀16, ?_⟩
  intro N hN u bCell S M_ram T_cell hu hb1 hb_hi hS1 hS_hi hMram hT D M_init c_init hGood
  have h := hCore N hN u bCell S M_ram 1 T_cell hu hb1 hb_hi hS1 hS_hi hMram le_rfl hT
    (fun _ => D) (fun _ => M_init) (fun _ => c_init)
    (fun ks hnd hlen => ⟨⟨0, Nat.zero_lt_one⟩, hGood ks hnd hlen⟩)
  simpa using h

/-- **Theorem 9(c)(2) (Randomized amortized `CleanKill` trade-off for 1-round parallel and
1-round-adaptive structures):**
Every randomized 1-round parallel (`HasIOReadRounds 1`) or 1-round-adaptive (`HasIOReadRounds 2`
and `HasIORound1WidthAtMost 1`) structure over any finite probability space `(Ω, μ)` with
`K := ⌊2^{H(μ)/(1 - γ)}⌋` obeys `K * T > (1/128) * (log₂ R'_eff / log₂ log₂ R'_eff) - 1` OR
`(4 * K * ⌈T⌉ + 1) * (max (log₂ C) 1 + H(μ) / (1 - γ)) > H_dec / 8`.
In linear space with `O(1)` amortized probes, this gives `H(μ) / (1 - γ) = Ω(log log log N)`
(exponentially improving Theorem 6(a)(2)'s `Ω(log log log log N)`). -/
theorem thm9c_randomized_amortized_cleankill_tradeoff
    (N u bCell S M_ram : ℕ) (δ T γ : ℝ)
    (hN : 16 ≤ N)
    (_hu : 1 ≤ u)
    (_hbCell : 1 ≤ bCell)
    (_hS : 1 ≤ S)
    (hδ0 : 0 ≤ δ)
    (_hδ1 : δ < 1)
    (hT : 1 ≤ T)
    (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1)
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] (μ : Ω → ℝ) (hμ : IsProbDist μ)
    (hMram :
      let K : ℕ := Nat.floor ((2 : ℝ) ^ (shannonEntropy μ / (1 - γ)))
      ((M_ram + Nat.clog 2 K : ℕ) : ℝ) ≤ Real.sqrt (N : ℝ))
    (hReff :
      let C : ℕ := max 1 (Nat.ceil ((S : ℝ) / (N : ℝ)))
      let K : ℕ := Nat.floor ((2 : ℝ) ^ (shannonEntropy μ / (1 - γ)))
      let W'_eff : ℕ := effWidth bCell ((K * C) * N)
      (2 : ℝ) ^ (64 : ℕ) ≤
        min (Real.logb 2 (N : ℝ)) (decHeadroom N u δ) / max (Real.logb 2 (W'_eff : ℝ)) 1)
    (D : Ω → ParMembershipStructure u bCell S M_ram)
    (M_init : Ω → Mem bCell S) (c_init : Ω → Fin (2 ^ M_ram))
    (hShape :
      (∀ (ω : Ω) (c : Fin (2 ^ M_ram)) (x : Fin (2 ^ u)), ((D ω).tree c (.lookup x)).HasIOReadRounds 1) ∨
      (∀ (ω : Ω) (c : Fin (2 ^ M_ram)) (x : Fin (2 ^ u)),
        ((D ω).tree c (.lookup x)).HasIOReadRounds 2 ∧ ((D ω).tree c (.lookup x)).HasIORound1WidthAtMost 1))
    (hD : ∀ seq : List (Op u),
      IsValidSeq N u seq → IsDeleteFreeDistinct seq →
      N ≤ seq.length → seq.length ≤ 2 * N →
      1 - γ ≤ ∑ ω ∈ Finset.univ.filter (fun ω =>
        CorrectlyExecutesParIODeltaAMQWithinAmortizedFrom (D ω) (M_init ω) (c_init ω) δ seq T), μ ω) :
    let C : ℕ := max 1 (Nat.ceil ((S : ℝ) / (N : ℝ)))
    let K : ℕ := Nat.floor ((2 : ℝ) ^ (shannonEntropy μ / (1 - γ)))
    let W'_eff : ℕ := effWidth bCell ((K * C) * N)
    let R'_eff : ℝ := min (Real.logb 2 (N : ℝ)) (decHeadroom N u δ) / max (Real.logb 2 (W'_eff : ℝ)) 1
    (1 / 128 : ℝ) * (Real.logb 2 R'_eff / Real.logb 2 (Real.logb 2 R'_eff)) - 1 < (K : ℝ) * T ∨
    decHeadroom N u δ / 8 <
      ((4 * K * Nat.ceil T + 1 : ℕ) : ℝ) * (max (Real.logb 2 (C : ℝ)) 1 + shannonEntropy μ / (1 - γ)) := by
  dsimp only
  set C : ℕ := max 1 (Nat.ceil ((S : ℝ) / (N : ℝ)))
  set τ : ℝ := shannonEntropy μ / (1 - γ)
  set K : ℕ := Nat.floor ((2 : ℝ) ^ τ)
  set W'_eff : ℕ := effWidth bCell ((K * C) * N)
  set H : ℝ := decHeadroom N u δ
  set R'_eff : ℝ := min (Real.logb 2 (N : ℝ)) H / max (Real.logb 2 (W'_eff : ℝ)) 1
  obtain ⟨hmass, hScard1, hScard_le⟩ := exists_heavy_subset_of_entropy hμ hγ0 hγ1
  set S_τ : Finset Ω := Finset.univ.filter fun ω => (2 : ℝ) ^ (-τ) ≤ μ ω
  have hScard_le_K : S_τ.card ≤ K := Nat.le_floor hScard_le
  have hK1 : 1 ≤ K := le_trans hScard1 hScard_le_K
  have hC1 : 1 ≤ C := le_max_left 1 _
  have hSC : S ≤ C * N := par_ceil_div_le_mul (by omega)
  have hW24 : 24 ≤ W'_eff := twentyfour_le_effWidth bCell ((K * C) * N)
  have hmaxW_pos : (0 : ℝ) < max (Real.logb 2 (W'_eff : ℝ)) 1 :=
    lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hReff_pos : 0 < R'_eff := lt_of_lt_of_le (by positivity) hReff
  have hmin_eq : R'_eff * max (Real.logb 2 (W'_eff : ℝ)) 1 = min (Real.logb 2 (N : ℝ)) H :=
    div_mul_cancel₀ _ hmaxW_pos.ne'
  by_contra hNeither
  push Not at hNeither
  obtain ⟨hKT_le, hSpace_le⟩ := hNeither
  set x' : ℝ := Real.logb 2 R'_eff
  have hx64 : (64 : ℝ) ≤ x' := by
    calc (64 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (64 : ℕ)) := (par_logb_two_pow_nat 64).symm
      _ ≤ Real.logb 2 R'_eff := Real.logb_le_logb_of_le (by norm_num) (by positivity) hReff
  have hlogx6 : (6 : ℝ) ≤ Real.logb 2 x' := by
    calc (6 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (6 : ℕ)) := (par_logb_two_pow_nat 6).symm
      _ ≤ Real.logb 2 x' := Real.logb_le_logb_of_le (by norm_num) (by positivity) (by norm_num; exact hx64)
  have hxpos : 0 < x' := by linarith
  have hlogxpos : 0 < Real.logb 2 x' := by linarith
  have h2R_x : (2 : ℝ) ^ x' = R'_eff := Real.rpow_logb (by norm_num) (by norm_num) hReff_pos
  set T_int : ℕ := Nat.ceil T
  have hTint1 : 1 ≤ T_int := Nat.ceil_pos.mpr (by linarith)
  have hTint_le_2T : (T_int : ℝ) ≤ 2 * T := by
    have hlt := Nat.ceil_lt_add_one (by linarith : 0 ≤ T); linarith
  set L : ℕ := 4 * K * T_int
  set uw : ℕ := L + 1
  have huw_ge5 : 5 ≤ uw := by
    have h4K : 4 ≤ 4 * K * T_int := by
      calc 4 = 4 * 1 * 1 := by ring
        _ ≤ 4 * K * T_int := Nat.mul_le_mul (Nat.mul_le_mul_left 4 hK1) hTint1
    dsimp [uw, L]; omega
  have huw_le : (uw : ℝ) ≤ (1 / 16 : ℝ) * (x' / Real.logb 2 x') := by
    have h1 : (K : ℝ) * (T_int : ℝ) ≤ 2 * ((K : ℝ) * T) := by
      have hm := mul_le_mul_of_nonneg_left hTint_le_2T (Nat.cast_nonneg K)
      linarith
    have h2 : (uw : ℝ) = 4 * ((K : ℝ) * (T_int : ℝ)) + 1 := by dsimp [uw, L]; push_cast; ring
    linarith
  have h4K_le_N : 4 * K ≤ N := by
    have hReff_le_logN : R'_eff ≤ Real.logb 2 (N : ℝ) := by
      have hmin_nn : 0 ≤ min (Real.logb 2 (N : ℝ)) H := by
        rw [← hmin_eq]; exact mul_nonneg hReff_pos.le hmaxW_pos.le
      have h1 : R'_eff ≤ min (Real.logb 2 (N : ℝ)) H / 1 :=
        div_le_div_of_nonneg_left hmin_nn zero_lt_one (le_max_right _ _)
      linarith [min_le_left (Real.logb 2 (N : ℝ)) H]
    have hx_le_N : x' ≤ (N : ℝ) := by
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
      have hlogN_le_N : Real.logb 2 (N : ℝ) ≤ (N : ℝ) := par_logb_two_le_self hN1
      have hR1 : (1 : ℝ) ≤ R'_eff := le_trans (by norm_num) hReff
      have hx_le_R : x' ≤ R'_eff := par_logb_two_le_self hR1
      linarith
    have h4KR : ((4 * K : ℕ) : ℝ) ≤ (uw : ℝ) := by
      have hL_ge : 4 * K ≤ L := by
        calc 4 * K = 4 * K * 1 := (mul_one _).symm
          _ ≤ 4 * K * T_int := Nat.mul_le_mul_left _ hTint1
      have : 4 * K ≤ uw := by dsimp [uw]; omega
      exact_mod_cast this
    have huw_le_x : (uw : ℝ) ≤ x' := by
      have hdiv : x' / Real.logb 2 x' ≤ x' :=
        (div_le_iff₀ hlogxpos).mpr (by
          have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ Real.logb 2 x' by linarith) hxpos.le
          linarith)
      linarith
    exact_mod_cast (le_trans h4KR (le_trans huw_le_x hx_le_N))
  have huw_le_x : (uw : ℝ) ≤ x' := by
    have hdiv : x' / Real.logb 2 x' ≤ x' :=
      (div_le_iff₀ hlogxpos).mpr (by
        have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ Real.logb 2 x' by linarith) hxpos.le
        linarith)
    linarith
  have hlog256uw : Real.logb 2 (256 * (uw : ℝ)) ≤ (7 / 3 : ℝ) * Real.logb 2 x' := by
    have h256 : Real.logb 2 (256 : ℝ) = 8 := by
      rw [show (256 : ℝ) = (2 : ℝ) ^ (8 : ℕ) by norm_num, par_logb_two_pow_nat]; norm_num
    rw [Real.logb_mul (by norm_num) (by positivity), h256]
    have hlu := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) huw_le_x
    linarith
  -- Choose `ws = [L]` for 1-round parallel, or `ws = [1, L]` for 1-round-adaptive (after space embedding).
  have hPickWS : ∃ ws : List ℕ,
      ws.sum ≤ uw ∧
      parDepthExp ws ≤ (256 * uw) ^ (2 * uw + 2) ∧
      ∀ (ω : Ω) (c : Fin (2 ^ M_ram)) (x : Fin (2 ^ u)),
        (extractTruncParROTree L (fun _ => none)
          ((embedParIOStructure hSC (D ω)).tree c (.lookup x))).HasRoundWidths ws := by
    rcases hShape with h1 | h2
    · refine ⟨[L], by simp [uw], ?_, fun ω c x => ?_⟩
      · have hle := parDepthExp_singleton_le L
        have hexp : L + 2 ≤ 2 * uw + 2 := by dsimp [uw]; omega
        exact le_trans hle (Nat.pow_le_pow_right (by omega) hexp)
      · simpa [List.replicate] using extractTruncParROTree_roundWidths_replicate (k := 1) (L := L)
          (fun _ => none) ((embedParIOStructure hSC (D ω)).tree c (.lookup x))
          (embedParIOTree_readRounds hSC _ (h1 ω c x))
    · refine ⟨[1, L], by simp [uw]; omega, ?_, fun ω c x => ?_⟩
      · have hle := parDepthExp_one_adaptive_le L
        have heq : 2 * L + 4 = 2 * uw + 2 := by dsimp [uw]; omega
        rwa [heq] at hle
      · exact extractTruncParROTree_roundWidths_oneAdaptive le_rfl (fun _ => none)
          ((embedParIOStructure hSC (D ω)).tree c (.lookup x))
          (embedParIOTree_readRounds hSC _ (h2 ω c x).1)
          (embedParIOTree_round1Width hSC _ (h2 ω c x).2)
  obtain ⟨ws, hws_sum_le, hE_nat, hws_widths⟩ := hPickWS
  have hE_le : ((parDepthExp ws : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((7 / 12 : ℝ) * x') := by
    have hcast : ((parDepthExp ws : ℕ) : ℝ) ≤ (256 * (uw : ℝ)) ^ (2 * uw + 2) := by
      exact_mod_cast hE_nat
    have heq : (256 * (uw : ℝ)) ^ (2 * uw + 2) =
        (2 : ℝ) ^ (((2 * uw + 2 : ℕ) : ℝ) * Real.logb 2 (256 * (uw : ℝ))) := by
      rw [mul_comm ((2 * uw + 2 : ℕ) : ℝ), Real.rpow_mul (by norm_num),
        Real.rpow_logb (by norm_num) (by norm_num) (by positivity), Real.rpow_natCast]
    have hexp : ((2 * uw + 2 : ℕ) : ℝ) * Real.logb 2 (256 * (uw : ℝ)) ≤ (7 / 12 : ℝ) * x' := by
      have hlog_nn : 0 ≤ Real.logb 2 (256 * (uw : ℝ)) :=
        Real.logb_nonneg (by norm_num) (by
          have : (5 : ℝ) ≤ (uw : ℝ) := by exact_mod_cast huw_ge5
          linarith)
      have h2u2 : ((2 * uw + 2 : ℕ) : ℝ) ≤ (12 / 5 : ℝ) * (uw : ℝ) := by
        have h5 : (5 : ℝ) ≤ (uw : ℝ) := by exact_mod_cast huw_ge5
        push_cast; linarith
      calc ((2 * uw + 2 : ℕ) : ℝ) * Real.logb 2 (256 * (uw : ℝ))
          ≤ ((12 / 5 : ℝ) * ((1 / 16 : ℝ) * (x' / Real.logb 2 x'))) * ((7 / 3 : ℝ) * Real.logb 2 x') :=
            mul_le_mul (le_trans h2u2 (mul_le_mul_of_nonneg_left huw_le (by norm_num)))
              hlog256uw hlog_nn (by positivity)
        _ = (7 / 20 : ℝ) * x' := by field_simp [hlogxpos.ne']; ring
        _ ≤ (7 / 12 : ℝ) * x' := by linarith
    calc ((parDepthExp ws : ℕ) : ℝ)
        ≤ (2 : ℝ) ^ (((2 * uw + 2 : ℕ) : ℝ) * Real.logb 2 (256 * (uw : ℝ))) := heq ▸ hcast
      _ ≤ (2 : ℝ) ^ ((7 / 12 : ℝ) * x') := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
  let β₁ : ℕ := 1000000 * 21 ^ ws.sum * L
  let β : ℕ := max β₁ W'_eff
  have hβ₁_ge : 1000000 ≤ β₁ := by
    have h1 : 1 ≤ 21 ^ ws.sum := Nat.one_le_pow _ _ (by norm_num)
    have hL1 : 1 ≤ L := Nat.mul_pos (Nat.mul_pos (by norm_num) hK1) hTint1
    calc 1000000 = 1000000 * 1 * 1 := by ring
      _ ≤ 1000000 * 21 ^ ws.sum * L := Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) hL1
  have hβ1 : 1000000 ≤ β := le_trans hβ₁_ge (le_max_left _ _)
  have hlogβ₁ : Real.logb 2 (β₁ : ℝ) ≤ x' := by
    have hβ₁_pow : β₁ ≤ 2 ^ (20 + 6 * uw) := by
      have ha : 1000000 ≤ 2 ^ 20 := by norm_num
      have hb : 21 ^ ws.sum ≤ 2 ^ (5 * uw) := by
        calc 21 ^ ws.sum ≤ (2 ^ 5) ^ ws.sum := Nat.pow_le_pow_left (by norm_num) _
          _ = 2 ^ (5 * ws.sum) := by rw [← pow_mul]
          _ ≤ 2 ^ (5 * uw) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hc : L ≤ 2 ^ uw :=
        le_trans (par_nat_le_two_pow L) (Nat.pow_le_pow_right (by norm_num) (by dsimp [uw]; omega))
      calc β₁ ≤ 2 ^ 20 * 2 ^ (5 * uw) * 2 ^ uw := Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc
        _ = 2 ^ (20 + 6 * uw) := by rw [← pow_add, ← pow_add]; congr 1; ring
    have h1 : Real.logb 2 (β₁ : ℝ) ≤ ((20 + 6 * uw : ℕ) : ℝ) := by
      calc Real.logb 2 (β₁ : ℝ)
          ≤ Real.logb 2 ((2 : ℝ) ^ (20 + 6 * uw)) :=
            Real.logb_le_logb_of_le (by norm_num) (by positivity) (by exact_mod_cast hβ₁_pow)
        _ = ((20 + 6 * uw : ℕ) : ℝ) := par_logb_two_pow_nat _
    have h2 : (uw : ℝ) ≤ x' / 96 := by
      refine le_trans huw_le ?_
      have : x' / Real.logb 2 x' ≤ x' / 6 := div_le_div_of_nonneg_left hxpos.le (by norm_num) hlogx6
      linarith
    push_cast at h1; linarith
  have hElogβ : ((parDepthExp ws : ℕ) : ℝ) * Real.logb 2 (β : ℝ) ≤
      (1 / 4 : ℝ) * min (Real.logb 2 (N : ℝ)) H := by
    rw [← hmin_eq]
    exact par_E_mul_log_beta_le_quarter hx64 h2R_x hE_le (Nat.cast_nonneg _)
      (by omega) (by omega) hlogβ₁
  have hβpos : (0 : ℝ) < (β : ℝ) := by positivity
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hβE_eq : ((β ^ parDepthExp ws : ℕ) : ℝ) =
      (2 : ℝ) ^ (((parDepthExp ws : ℕ) : ℝ) * Real.logb 2 (β : ℝ)) := by
    push_cast
    rw [mul_comm ((parDepthExp ws : ℕ) : ℝ), Real.rpow_mul (by norm_num),
      Real.rpow_logb (by norm_num) (by norm_num) hβpos, Real.rpow_natCast]
  have hβE_le_sqrtN : ((β ^ parDepthExp ws : ℕ) : ℝ) ≤ Real.sqrt (N : ℝ) := by
    rw [hβE_eq, Real.sqrt_eq_rpow]
    have hN_half : (N : ℝ) ^ (1 / 2 : ℝ) = (2 : ℝ) ^ ((1 / 2 : ℝ) * Real.logb 2 (N : ℝ)) := by
      rw [mul_comm (1 / 2 : ℝ), Real.rpow_mul (by norm_num),
        Real.rpow_logb (by norm_num) (by norm_num) hNpos]
    rw [hN_half]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hlogN_nn : 0 ≤ Real.logb 2 (N : ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ N by omega))
    have hmin_le := min_le_left (Real.logb 2 (N : ℝ)) H
    linarith
  have hβN : β ^ parDepthExp ws ≤ N := by
    have hsq_le : Real.sqrt (N : ℝ) ≤ (N : ℝ) := by
      have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
      have hN2 : (N : ℝ) ≤ (N : ℝ) ^ 2 := by
        simpa [one_mul, sq] using mul_le_mul_of_nonneg_right h1 hNpos.le
      exact (Real.sqrt_le_left hNpos.le).mpr hN2
    exact_mod_cast le_trans hβE_le_sqrtN hsq_le
  have hB_cat : ((Nat.clog 2 K + M_ram : ℕ) : ℝ) ≤ (N : ℝ) / (β : ℝ) ^ parDExp ws := by
    have hd_le : (β : ℝ) ^ parDExp ws ≤ (β : ℝ) ^ parDepthExp ws :=
      pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ β by omega)) (parDExp_le_parDepthExp ws)
    have hsq_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
    have hdiv : Real.sqrt (N : ℝ) = (N : ℝ) / Real.sqrt (N : ℝ) := by
      rw [eq_div_iff hsq_pos.ne', Real.mul_self_sqrt hNpos.le]
    have hMcomm : ((Nat.clog 2 K + M_ram : ℕ) : ℝ) ≤ Real.sqrt (N : ℝ) := by
      simpa [Nat.add_comm] using hMram
    calc ((Nat.clog 2 K + M_ram : ℕ) : ℝ) ≤ Real.sqrt (N : ℝ) := hMcomm
      _ = (N : ℝ) / Real.sqrt (N : ℝ) := hdiv
      _ ≤ (N : ℝ) / (β : ℝ) ^ parDepthExp ws :=
          div_le_div_of_nonneg_left hNpos.le (by positivity) (by exact_mod_cast hβE_le_sqrtN)
      _ ≤ (N : ℝ) / (β : ℝ) ^ parDExp ws :=
          div_le_div_of_nonneg_left hNpos.le (by positivity) hd_le
  have hKClog : ((ws.sum : ℕ) : ℝ) * Real.logb 2 ((K * C : ℕ) : ℝ) ≤ (1 / 8 : ℝ) * H := by
    have hlogK_le : Real.logb 2 (K : ℝ) ≤ τ := by
      have hK_le_2τ : (K : ℝ) ≤ (2 : ℝ) ^ τ := Nat.floor_le (by positivity)
      have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hK_le_2τ
      rwa [Real.logb_rpow (by norm_num) (by norm_num)] at h1
    have hlogKC : Real.logb 2 ((K * C : ℕ) : ℝ) ≤ max (Real.logb 2 (C : ℝ)) 1 + τ := by
      rw [Nat.cast_mul, Real.logb_mul (by positivity) (by positivity)]
      linarith [le_max_left (Real.logb 2 (C : ℝ)) (1 : ℝ)]
    have hmax_nn : 0 ≤ max (Real.logb 2 (C : ℝ)) 1 + τ := by
      have hτ_nn : 0 ≤ τ := by
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ τ := le_trans (by exact_mod_cast hScard1) hScard_le
        by_contra hlt; push Not at hlt
        have : (2 : ℝ) ^ τ < (2 : ℝ) ^ (0 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hlt
        rw [Real.rpow_zero] at this; linarith
      linarith [le_max_right (Real.logb 2 (C : ℝ)) (1 : ℝ)]
    have hws_le_R : ((ws.sum : ℕ) : ℝ) ≤ (uw : ℝ) := by exact_mod_cast hws_sum_le
    calc ((ws.sum : ℕ) : ℝ) * Real.logb 2 ((K * C : ℕ) : ℝ)
        ≤ (uw : ℝ) * (max (Real.logb 2 (C : ℝ)) 1 + τ) :=
          mul_le_mul hws_le_R hlogKC (Real.logb_nonneg (by norm_num) (by exact_mod_cast Nat.mul_pos hK1 hC1)) (by positivity)
      _ ≤ H / 8 := hSpace_le
      _ = (1 / 8 : ℝ) * H := by ring
  have hβU : (N : ℝ) * ((K * C : ℕ) : ℝ) ^ ws.sum * (1 + δ * (2 : ℝ) ^ u / (N : ℝ)) *
      (β : ℝ) ^ parDepthExp ws ≤ (2 : ℝ) ^ u := by
    have hKCpos : (0 : ℝ) < ((K * C : ℕ) : ℝ) := by positivity
    have hKC_eq : ((K * C : ℕ) : ℝ) ^ ws.sum =
        (2 : ℝ) ^ (((ws.sum : ℕ) : ℝ) * Real.logb 2 ((K * C : ℕ) : ℝ)) := by
      rw [mul_comm ((ws.sum : ℕ) : ℝ), Real.rpow_mul (by norm_num),
        Real.rpow_logb (by norm_num) (by norm_num) hKCpos, Real.rpow_natCast]
    have hNΛ := par_decHeadroom_mul_le (show 1 ≤ N by omega) (u := u) hδ0
    have hElogH : ((parDepthExp ws : ℕ) : ℝ) * Real.logb 2 (β : ℝ) ≤ (1 / 4 : ℝ) * H :=
      le_trans hElogβ (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num))
    have hH_nn : 0 ≤ H := by
      have : (0 : ℝ) ≤ min (Real.logb 2 (N : ℝ)) H := by
        rw [← hmin_eq]; exact mul_nonneg hReff_pos.le hmaxW_pos.le
      exact le_trans this (min_le_right _ _)
    calc (N : ℝ) * ((K * C : ℕ) : ℝ) ^ ws.sum * (1 + δ * (2 : ℝ) ^ u / (N : ℝ)) * (β : ℝ) ^ parDepthExp ws
        = ((N : ℝ) * (1 + δ * (2 : ℝ) ^ u / (N : ℝ))) *
            (((K * C : ℕ) : ℝ) ^ ws.sum * ((β ^ parDepthExp ws : ℕ) : ℝ)) := by push_cast; ring
      _ ≤ (2 : ℝ) ^ ((u : ℝ) - H) *
            ((2 : ℝ) ^ (((ws.sum : ℕ) : ℝ) * Real.logb 2 ((K * C : ℕ) : ℝ)) *
              (2 : ℝ) ^ (((parDepthExp ws : ℕ) : ℝ) * Real.logb 2 (β : ℝ))) := by
          rw [← hKC_eq, ← hβE_eq]
          exact mul_le_mul_of_nonneg_right hNΛ (by positivity)
      _ = (2 : ℝ) ^ (((u : ℝ) - H) +
            (((ws.sum : ℕ) : ℝ) * Real.logb 2 ((K * C : ℕ) : ℝ) +
              ((parDepthExp ws : ℕ) : ℝ) * Real.logb 2 (β : ℝ))) := by
          rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
      _ ≤ (2 : ℝ) ^ (u : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = (2 : ℝ) ^ u := Real.rpow_natCast 2 u
  -- Build a `K`-bank family covering `S_τ` (repeating elements modulo `S_τ.card` if `S_τ.card < K`).
  let eqv : Fin S_τ.card ≃ S_τ := S_τ.equivFin.symm
  let bankOf : Fin K → Ω := fun i => (eqv ⟨i.val % S_τ.card, Nat.mod_lt i.val (by omega)⟩).1
  obtain ⟨seq, hval, hdf, hlo, hhi, hbad⟩ :=
    par_cleankill_ensemble_amortized_lower_bound N u bCell W'_eff K C T_int β M_ram ws δ
      hN hK1 h4K_le_N hC1 hTint1 hδ0 hβ1 hW24 (bCell_le_effWidth _ _)
      (two_mul_clog_le_effWidth _ _) (le_max_right _ _) (le_max_left _ _)
      hB_cat hβN hβU
      (fun i => embedParIOStructure hSC (D (bankOf i)))
      (fun i c x => hws_widths (bankOf i) c x)
      (fun i => padIOMem hSC (M_init (bankOf i)))
      (fun i => c_init (bankOf i))
  -- Contradict `hD` via `S_τ`.
  have hfail : ∑ ω ∈ Finset.univ.filter (fun ω =>
      ¬ CorrectlyExecutesParIODeltaAMQWithinAmortizedFrom (D ω) (M_init ω) (c_init ω) δ seq T), μ ω ≤ γ := by
    have hpart := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun ω => CorrectlyExecutesParIODeltaAMQWithinAmortizedFrom (D ω) (M_init ω) (c_init ω) δ seq T) μ
    rw [hμ.2] at hpart; linarith [hD seq hval hdf hlo hhi]
  have hsub : S_τ ⊆ Finset.univ.filter (fun ω =>
      ¬ CorrectlyExecutesParIODeltaAMQWithinAmortizedFrom (D ω) (M_init ω) (c_init ω) δ seq T) := by
    intro ω hω
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hok => ?_⟩
    let idxS : Fin S_τ.card := eqv.symm ⟨ω, hω⟩
    let idxK : Fin K := ⟨idxS.val, lt_of_lt_of_le idxS.isLt hScard_le_K⟩
    have hbank : bankOf idxK = ω := by
      dsimp only [bankOf, idxK]
      have hmod : idxS.val % S_τ.card = idxS.val := Nat.mod_eq_of_lt idxS.isLt
      have hfin : (⟨idxS.val % S_τ.card, Nat.mod_lt idxS.val (by omega)⟩ : Fin S_τ.card) = idxS :=
        Fin.ext hmod
      rw [hfin]; simp [idxS]
    have hbi := hbad idxK
    rw [correctlyExecutesParIODeltaAMQWithinAmortizedFrom_embedParIOStructure, hbank] at hbi
    exact hbi ⟨hok.1, le_trans hok.2 (mul_le_mul_of_nonneg_right (Nat.le_ceil T) (Nat.cast_nonneg _))⟩
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun ω _ _ => hμ.1 ω)
  linarith

end CellProbeMembership.Parallel
