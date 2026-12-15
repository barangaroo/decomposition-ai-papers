import GenomicSep.BridgeA
import GenomicSep.LowerBounds

/-!
# Bridge (b) & Monolithic End-to-End Cauchy-Trace Rank-`r` Separation Theorems

Closes §5.2 Bridge (b) completely inside Core-Lean 4 (zero Mathlib, zero square roots):
1. Exact rational column-space Gram–Schmidt (`gramSchmidtFin`) on any rank-`r` factorization
   `U * V` (`U : Fin m → Fin r → ℚ`, `V : Fin r → Fin n → ℚ`), yielding an orthogonal
   spanning basis `qs` of length `p ≤ r`.
2. `rank_r_frob_lower_bound`: For EVERY `m, n, r : Nat`, EVERY `c ≥ 0`, EVERY scaled
   row-orthogonal matrix `M` (`M Mᵀ = c I_m`), and EVERY rank-`r` factorization `U * V`,
   `((m : ℚ) - (r : ℚ)) * c ≤ frobSqRectRat m n M (rankRFactor m n r U V)`.
3. Exact canonical `Fin (2^n) ↔ BoolVec n` `Int`-to-`Rat` sum isomorphism (`sumFinRat_natToBoolVec`).
4. Monolithic End-to-End Theorem `cauchy_trace_rank_r_frob_lower_bound` (all `F, m, s ≤ t, r`)
   and concrete zero-hypothesis instantiations for `GF4` (`N = 16`) and `GF8`
   (`N = 512` balanced cut, and `N = 4096` unbalanced `|S| = K - 2 = 2` cut!).
-/

namespace GenomicSep

-- ==========================================================================
-- Part 1: Exact Rational Column-Space Gram–Schmidt & Rank-r Frobenius Bound
-- ==========================================================================

/-- Explicit rank-`r` matrix factorization `(U * V)_{i,j} = ∑_{a < r} U_{i,a} * V_{a,j}`. -/
def rankRFactor (m n r : Nat) (U : Fin m → Fin r → Rat) (V : Fin r → Fin n → Rat) :
    Fin m → Fin n → Rat :=
  fun i j ↦ sumFinRat r (fun a ↦ U i a * V a j)

/-- Sum of a list of rationals. -/
def sumListRat : List Rat → Rat
  | [] => 0
  | x :: xs => x + sumListRat xs

theorem sumListRat_nonneg (xs : List Rat) (h : ∀ x ∈ xs, (0 : Rat) ≤ x) :
    (0 : Rat) ≤ sumListRat xs := by
  induction xs with
  | nil => simp [sumListRat]
  | cons x rest ih =>
    simp only [sumListRat]
    have hx := h x (List.Mem.head rest)
    have hrest := ih (fun y hy ↦ h y (List.Mem.tail x hy))
    grind only

theorem sumListRat_const {m : Nat} (xs : List (Fin m → Rat)) (c : Rat) :
    sumListRat (xs.map (fun _ ↦ c)) = (xs.length : Rat) * c := by
  induction xs with
  | nil => simp [sumListRat]
  | cons _ rest ih =>
    simp only [List.map_cons, sumListRat, ih, List.length_cons]
    have hcast : ((rest.length + 1 : Nat) : Rat) = (rest.length : Rat) + 1 := by grind only
    rw [hcast]; grind only

/-- Orthogonal projection onto the span of a list of pairwise orthogonal nonzero vectors `qs`. -/
def projList (m : Nat) : List (Fin m → Rat) → (Fin m → Rat) → (Fin m → Rat)
  | [], _ => fun _ ↦ 0
  | q :: rest, x =>
    fun i ↦ (dotRat m x q / dotRat m q q) * q i + projList m rest x i

/-- Pairwise orthogonal list of strictly nonzero vectors in `ℚᵐ`. -/
def IsOrthBasis (m : Nat) : List (Fin m → Rat) → Prop
  | [] => True
  | q :: rest =>
    (0 : Rat) < dotRat m q q ∧ (∀ q' ∈ rest, dotRat m q q' = 0) ∧ IsOrthBasis m rest

theorem dotRat_zero_left (m : Nat) (v : Fin m → Rat) : dotRat m (fun _ ↦ 0) v = 0 := by
  unfold dotRat
  exact Eq.trans (sumFinRat_congr m _ _ (fun i ↦ by grind only)) (sumFinRat_zero m)

theorem dotRat_zero_right (m : Nat) (u : Fin m → Rat) : dotRat m u (fun _ ↦ 0) = 0 := by
  rw [dotRat_comm]; exact dotRat_zero_left m u

theorem dotRat_add_left (m : Nat) (u v w : Fin m → Rat) :
    dotRat m (fun i ↦ u i + v i) w = dotRat m u w + dotRat m v w := by
  unfold dotRat
  rw [← sumFinRat_add]
  exact sumFinRat_congr m _ _ (fun i ↦ by grind only)

theorem dotRat_add_right (m : Nat) (u v w : Fin m → Rat) :
    dotRat m u (fun i ↦ v i + w i) = dotRat m u v + dotRat m u w := by
  rw [dotRat_comm, dotRat_add_left, dotRat_comm m v u, dotRat_comm m w u]

theorem dotRat_self_eq_zero_iff : ∀ (m : Nat) (v : Fin m → Rat),
    dotRat m v v = 0 ↔ ∀ i : Fin m, v i = 0
  | 0, _ => by
    constructor
    · intro _ i; exact Fin.elim0 i
    · intro _; rfl
  | m + 1, v => by
    unfold dotRat
    simp only [sumFinRat]
    constructor
    · intro h
      have h0_nn : (0 : Rat) ≤ v 0 * v 0 := rat_sq_nonneg (v 0)
      have ht_nn : (0 : Rat) ≤ dotRat m (fun i ↦ v i.succ) (fun i ↦ v i.succ) :=
        dotRat_nonneg m (fun i ↦ v i.succ)
      have h0 : v 0 * v 0 = 0 := by
        unfold dotRat at ht_nn; grind only
      have ht : dotRat m (fun i ↦ v i.succ) (fun i ↦ v i.succ) = 0 := by
        unfold dotRat; unfold dotRat at ht_nn; grind only
      have hv0 : v 0 = 0 := by grind only
      have hvt : ∀ j : Fin m, v j.succ = 0 := (dotRat_self_eq_zero_iff m (fun i ↦ v i.succ)).mp ht
      intro i
      refine Fin.cases hv0 hvt i
    · intro hv
      have hv0 : v 0 = 0 := hv 0
      have hvt : sumFinRat m (fun i ↦ v i.succ * v i.succ) = 0 :=
        (dotRat_self_eq_zero_iff m (fun i ↦ v i.succ)).mpr (fun j ↦ hv j.succ)
      rw [hv0, hvt]; grind only

theorem dotRat_projList_mem (m : Nat) :
    ∀ (qs : List (Fin m → Rat)), IsOrthBasis m qs →
      ∀ (x : Fin m → Rat) (q₀ : Fin m → Rat), q₀ ∈ qs →
        dotRat m (projList m qs x) q₀ = dotRat m x q₀
  | [], _, _, _, hmem => nomatch hmem
  | q :: rest, ⟨hpos, horth, hrest⟩, x, q₀, hmem => by
    simp only [projList, dotRat_add_left, dotRat_scale_left]
    cases hmem with
    | head =>
      have htail : dotRat m (projList m rest x) q = 0 := by
        clear hpos
        induction rest with
        | nil => exact dotRat_zero_left m q
        | cons q1 r1 ih =>
          rcases hrest with ⟨_, _, hr1⟩
          have hqq1 : dotRat m q q1 = 0 := horth q1 (List.Mem.head r1)
          have hq1q : dotRat m q1 q = 0 := by rw [dotRat_comm]; exact hqq1
          simp only [projList, dotRat_add_left, dotRat_scale_left, hq1q]
          have hrest0 := ih (fun q' hq' ↦ horth q' (List.Mem.tail q1 hq')) hr1
          rw [hrest0]; grind only
      have hne : dotRat m q q ≠ 0 := by grind only
      rw [htail, Rat.div_mul_cancel hne]; grind only
    | tail _ hmem' =>
      have hqq0 : dotRat m q q₀ = 0 := horth q₀ hmem'
      rw [hqq0, dotRat_projList_mem m rest hrest x q₀ hmem']; grind only

theorem dotRat_residual_mem (m : Nat) (qs : List (Fin m → Rat)) (hb : IsOrthBasis m qs)
    (x q₀ : Fin m → Rat) (hmem : q₀ ∈ qs) :
    dotRat m (fun i ↦ x i - projList m qs x i) q₀ = 0 := by
  rw [dotRat_sub_left, dotRat_projList_mem m qs hb x q₀ hmem]; grind only

theorem dotRat_projList_eq_sum (m : Nat) :
    ∀ (qs : List (Fin m → Rat)), IsOrthBasis m qs →
      ∀ (x y : Fin m → Rat),
        dotRat m (projList m qs x) y =
          sumListRat (qs.map (fun q ↦ (dotRat m x q * dotRat m y q) / dotRat m q q))
  | [], _, _, y => by simp [projList, sumListRat, dotRat_zero_left]
  | q :: rest, ⟨_, _, hrest⟩, x, y => by
    simp only [projList, List.map_cons, sumListRat, dotRat_add_left, dotRat_scale_left,
      dotRat_projList_eq_sum m rest hrest x y]
    rw [dotRat_comm m q y]; grind only

theorem projList_add (m : Nat) : ∀ (qs : List (Fin m → Rat)) (x y : Fin m → Rat),
    projList m qs (fun i ↦ x i + y i) = fun i ↦ projList m qs x i + projList m qs y i
  | [], _, _ => by funext i; simp only [projList]; grind only
  | q :: rest, x, y => by
    funext i
    simp only [projList, dotRat_add_left]
    have hrest := congrFun (projList_add m rest x y) i
    rw [hrest]; grind only

theorem projList_scale (m : Nat) : ∀ (qs : List (Fin m → Rat)) (c : Rat) (x : Fin m → Rat),
    projList m qs (fun i ↦ c * x i) = fun i ↦ c * projList m qs x i
  | [], _, _ => by funext i; simp [projList]
  | q :: rest, c, x => by
    funext i
    simp only [projList, dotRat_scale_left]
    have hrest := congrFun (projList_scale m rest c x) i
    rw [hrest]; grind only

theorem projList_zero (m : Nat) : ∀ (qs : List (Fin m → Rat)),
    projList m qs (fun _ ↦ 0) = fun _ ↦ 0
  | [] => rfl
  | q :: rest => by
    funext i
    simp only [projList, dotRat_zero_left]
    have hrest := congrFun (projList_zero m rest) i
    rw [hrest]; grind only

theorem projList_sumFin (m : Nat) (qs : List (Fin m → Rat)) :
    ∀ (r : Nat) (f : Fin r → Fin m → Rat),
      projList m qs (fun i ↦ sumFinRat r (fun a ↦ f a i)) =
        fun i ↦ sumFinRat r (fun a ↦ projList m qs (f a) i)
  | 0, _ => by simp only [sumFinRat]; exact projList_zero m qs
  | r + 1, f => by
    simp only [sumFinRat]
    rw [projList_add m qs (f 0) (fun i ↦ sumFinRat r (fun a ↦ f a.succ i)),
        projList_sumFin m qs r (fun a ↦ f a.succ)]

private theorem sumListRat_map_orth_zero (m : Nat) :
    ∀ (qs : List (Fin m → Rat)) (x w : Fin m → Rat),
      (∀ q ∈ qs, dotRat m w q = 0) →
      sumListRat (qs.map (fun q ↦ (dotRat m x q * dotRat m w q) / dotRat m q q)) = 0
  | [], _, _, _ => rfl
  | q :: rest, x, w, hw => by
    simp only [List.map_cons, sumListRat]
    have hq : dotRat m w q = 0 := hw q (List.Mem.head rest)
    have ht := sumListRat_map_orth_zero m rest x w (fun q' hq' ↦ hw q' (List.Mem.tail q hq'))
    rw [hq, ht]; grind only

/-- Single Gram–Schmidt step on `u ∈ ℚᵐ` against an existing orthogonal basis `qs`. -/
def gramSchmidtStep (m : Nat) (qs : List (Fin m → Rat)) (u : Fin m → Rat) :
    List (Fin m → Rat) :=
  let w : Fin m → Rat := fun i ↦ u i - projList m qs u i
  if dotRat m w w == 0 then qs else w :: qs

theorem gramSchmidtStep_spec (m : Nat) (qs : List (Fin m → Rat)) (hb : IsOrthBasis m qs)
    (u : Fin m → Rat) :
    IsOrthBasis m (gramSchmidtStep m qs u) ∧
    (gramSchmidtStep m qs u).length ≤ qs.length + 1 ∧
    projList m (gramSchmidtStep m qs u) u = u ∧
    ∀ v : Fin m → Rat, projList m qs v = v → projList m (gramSchmidtStep m qs u) v = v := by
  let w : Fin m → Rat := fun i ↦ u i - projList m qs u i
  have hworth : ∀ q ∈ qs, dotRat m w q = 0 := fun q hq ↦ dotRat_residual_mem m qs hb u q hq
  by_cases hww : dotRat m w w = 0
  · have hbeq : (dotRat m w w == 0) = true := by simp [hww]
    have hgs : gramSchmidtStep m qs u = qs := by
      unfold gramSchmidtStep; dsimp only; rw [hbeq]; rfl
    rw [hgs]
    have hw0 : ∀ i, w i = 0 := (dotRat_self_eq_zero_iff m w).mp hww
    have hpu : projList m qs u = u := by
      funext i; have hi := hw0 i; dsimp only [w] at hi; grind only
    exact ⟨hb, by omega, hpu, fun v hv ↦ hv⟩
  · have hbeq : (dotRat m w w == 0) = false := by
      cases h : (dotRat m w w == 0)
      · rfl
      · exact False.elim (hww (eq_of_beq h))
    have hgs : gramSchmidtStep m qs u = w :: qs := by
      unfold gramSchmidtStep; dsimp only; rw [hbeq]; rfl
    rw [hgs]
    have hpos : (0 : Rat) < dotRat m w w := by
      have hnn := dotRat_nonneg m w; grind only
    have hb' : IsOrthBasis m (w :: qs) := ⟨hpos, hworth, hb⟩
    have hdot_uw : dotRat m u w = dotRat m w w := by
      have hpw : dotRat m (projList m qs u) w = 0 := by
        rw [dotRat_projList_eq_sum m qs hb u w]
        exact sumListRat_map_orth_zero m qs u w hworth
      have hw_def : dotRat m w w = dotRat m u w - dotRat m (projList m qs u) w :=
        dotRat_sub_left m u (projList m qs u) w
      rw [hpw] at hw_def; grind only
    have hpu : projList m (w :: qs) u = u := by
      funext i
      simp only [projList, hdot_uw]
      have hne : dotRat m w w ≠ 0 := hww
      have hdiv : dotRat m w w / dotRat m w w = 1 := by grind only
      rw [hdiv]; dsimp only [w]; grind only
    have hpres : ∀ v : Fin m → Rat, projList m qs v = v → projList m (w :: qs) v = v := by
      intro v hv
      have hvw : dotRat m v w = 0 := by
        rw [← hv, dotRat_projList_eq_sum m qs hb v w]
        exact sumListRat_map_orth_zero m qs v w hworth
      funext i
      simp only [projList, hvw]
      have hvi := congrFun hv i
      rw [hvi]; grind only
    exact ⟨hb', by simp, hpu, hpres⟩

/-- Full rational Gram–Schmidt over `r` vectors `cols : Fin r → Fin m → ℚ`. -/
def gramSchmidtFin (m : Nat) : (r : Nat) → (Fin r → Fin m → Rat) → List (Fin m → Rat)
  | 0, _ => []
  | r + 1, cols =>
    gramSchmidtStep m (gramSchmidtFin m r (fun a ↦ cols a.succ)) (cols 0)

theorem gramSchmidtFin_spec (m : Nat) : ∀ (r : Nat) (cols : Fin r → Fin m → Rat),
    IsOrthBasis m (gramSchmidtFin m r cols) ∧
    (gramSchmidtFin m r cols).length ≤ r ∧
    ∀ a : Fin r, projList m (gramSchmidtFin m r cols) (cols a) = cols a
  | 0, _ => ⟨trivial, Nat.le_refl 0, fun a ↦ Fin.elim0 a⟩
  | r + 1, cols => by
    obtain ⟨hb, hlen, hspan⟩ := gramSchmidtFin_spec m r (fun a ↦ cols a.succ)
    obtain ⟨hb', hlen', h0, hpres⟩ := gramSchmidtStep_spec m _ hb (cols 0)
    refine ⟨hb', ?_, fun a ↦ ?_⟩
    · simp only [gramSchmidtFin]; omega
    · refine Fin.cases h0 (fun a' ↦ hpres (cols a'.succ) (hspan a')) a

/-- **Orthogonal Pythagoras Inequality for `projList`**:
    If `qs` is an orthogonal nonzero list and `projList m qs b = b`, then
    `‖x‖² - ∑_{q ∈ qs} ⟨x, q⟩²/‖q‖² ≤ ‖x - b‖²`. -/
theorem pythagoras_projList (m : Nat) (qs : List (Fin m → Rat)) (hb : IsOrthBasis m qs)
    (x b : Fin m → Rat) (hb_span : projList m qs b = b) :
    dotRat m x x - sumListRat (qs.map (fun q ↦ (dotRat m x q * dotRat m x q) / dotRat m q q)) ≤
      dotRat m (fun i ↦ x i - b i) (fun i ↦ x i - b i) := by
  let px := projList m qs x
  let rx : Fin m → Rat := fun i ↦ x i - px i
  let db : Fin m → Rat := fun i ↦ px i - b i
  -- rx ⊥ every q ∈ qs, hence rx ⊥ px and rx ⊥ b, hence rx ⊥ db
  have hrx_orth_proj : ∀ y : Fin m → Rat, dotRat m rx (projList m qs y) = 0 := by
    intro y
    rw [dotRat_comm, dotRat_projList_eq_sum m qs hb y rx]
    exact sumListRat_map_orth_zero m qs y rx (fun q hq ↦ dotRat_residual_mem m qs hb x q hq)
  have hrx_db : dotRat m rx db = 0 := by
    dsimp only [db]
    rw [dotRat_sub_right, ← hb_span, hrx_orth_proj x, hrx_orth_proj b]; grind only
  have hsplit : (fun i ↦ x i - b i) = fun i ↦ rx i + db i := by
    funext i; dsimp only [rx, db]; grind only
  have hpyth : dotRat m (fun i ↦ x i - b i) (fun i ↦ x i - b i) =
      dotRat m rx rx + dotRat m db db := by
    rw [hsplit, dotRat_add_left, dotRat_add_right, dotRat_add_right, hrx_db, dotRat_comm m db rx, hrx_db]
    grind only
  have hrx_norm : dotRat m rx rx =
      dotRat m x x - sumListRat (qs.map (fun q ↦ (dotRat m x q * dotRat m x q) / dotRat m q q)) := by
    have hpx_eq : dotRat m rx rx = dotRat m x x - dotRat m px x := by
      dsimp only [rx]
      rw [dotRat_sub_right, hrx_orth_proj x, dotRat_sub_left]
      grind only
    rw [hpx_eq, dotRat_projList_eq_sum m qs hb x x]
  have hdb_nn : (0 : Rat) ≤ dotRat m db db := dotRat_nonneg m db
  rw [hpyth, hrx_norm]; grind only

/-- **Bridge (b) Main Theorem (`rank_r_frob_lower_bound` — ALL `m, n, r`, Zero Kernel Hypothesis!)**:
    For EVERY `m, n, r : Nat`, EVERY `c ≥ 0`, EVERY scaled row-orthogonal matrix
    `M : Fin m → Fin n → ℚ` (`M Mᵀ = c I_m`), and EVERY rank-`r` factorization
    `U : Fin m → Fin r → ℚ`, `V : Fin r → Fin n → ℚ`:
    `((m : ℚ) - (r : ℚ)) * c ≤ frobSqRectRat m n M (rankRFactor m n r U V)`! -/
theorem rank_r_frob_lower_bound (m n r : Nat) (c : Rat) (hc : (0 : Rat) ≤ c)
    (M : Fin m → Fin n → Rat)
    (horthM : ∀ i₁ i₂ : Fin m, sumFinRat n (fun j ↦ M i₁ j * M i₂ j) = if i₁ = i₂ then c else 0)
    (U : Fin m → Fin r → Rat) (V : Fin r → Fin n → Rat) :
    ((m : Rat) - (r : Rat)) * c ≤ frobSqRectRat m n M (rankRFactor m n r U V) := by
  let cols : Fin r → Fin m → Rat := fun a i ↦ U i a
  let qs := gramSchmidtFin m r cols
  obtain ⟨hb, hlen, hspan⟩ := gramSchmidtFin_spec m r cols
  -- Every column j of U * V lies in span(qs)
  have hcol_span : ∀ j : Fin n,
      projList m qs (fun i ↦ rankRFactor m n r U V i j) = fun i ↦ rankRFactor m n r U V i j := by
    intro j
    unfold rankRFactor
    have hcomm : (fun i ↦ sumFinRat r (fun a ↦ U i a * V a j)) =
        fun i ↦ sumFinRat r (fun a ↦ V a j * cols a i) := by
      funext i; apply sumFinRat_congr; intro a; dsimp only [cols]; grind only
    rw [hcomm, projList_sumFin]
    funext i
    apply sumFinRat_congr; intro a
    rw [projList_scale, hspan a]
  -- Apply Pythagoras to every column j of M - U*V
  have hcol_bound : ∀ j : Fin n,
      dotRat m (fun i ↦ M i j) (fun i ↦ M i j) -
        sumListRat (qs.map (fun q ↦ (dotRat m (fun i ↦ M i j) q * dotRat m (fun i ↦ M i j) q) / dotRat m q q)) ≤
      dotRat m (fun i ↦ M i j - rankRFactor m n r U V i j) (fun i ↦ M i j - rankRFactor m n r U V i j) :=
    fun j ↦ pythagoras_projList m qs hb (fun i ↦ M i j) (fun i ↦ rankRFactor m n r U V i j) (hcol_span j)
  have hsum_bound :
      sumFinRat n (fun j ↦
        dotRat m (fun i ↦ M i j) (fun i ↦ M i j) -
          sumListRat (qs.map (fun q ↦ (dotRat m (fun i ↦ M i j) q * dotRat m (fun i ↦ M i j) q) / dotRat m q q))) ≤
      frobSqRectRat m n M (rankRFactor m n r U V) := by
    unfold frobSqRectRat
    rw [sumFinRat_swap m n]
    exact sumFinRat_le n _ _ hcol_bound
  rw [sumFinRat_sub] at hsum_bound
  -- Term 1: ∑_j ‖M_{:,j}‖² = ∑_i (M Mᵀ)_{i,i} = m * c
  have hterm1 : sumFinRat n (fun j ↦ dotRat m (fun i ↦ M i j) (fun i ↦ M i j)) = (m : Rat) * c := by
    unfold dotRat
    rw [sumFinRat_swap n m]
    have hdiag : ∀ i : Fin m, sumFinRat n (fun j ↦ M i j * M i j) = c := by
      intro i; rw [horthM i i]; simp
    rw [sumFinRat_congr m _ _ hdiag]
    clear hdiag hsum_bound hcol_bound hcol_span hspan hlen hb qs cols horthM M U V
    induction m with
    | zero => simp [sumFinRat]
    | succ m' ih =>
      simp only [sumFinRat, ih]
      have hcast : ((m' + 1 : Nat) : Rat) = (m' : Rat) + 1 := by grind only
      rw [hcast]; grind only
  -- Term 2: ∑_j ∑_{q ∈ qs} ⟨M_{:,j}, q⟩² / ‖q‖² = ∑_{q ∈ qs} ‖Mᵀ q‖² / ‖q‖² = qs.length * c
  have hsum_swap_list : ∀ (ls : List (Fin m → Rat)), IsOrthBasis m ls →
      sumFinRat n (fun j ↦ sumListRat (ls.map (fun q ↦ (dotRat m (fun i ↦ M i j) q * dotRat m (fun i ↦ M i j) q) / dotRat m q q))) =
      (ls.length : Rat) * c := by
    intro ls
    induction ls with
    | nil =>
      intro _; simp [sumListRat, sumFinRat_zero]
    | cons q rest ih =>
      intro ⟨hpos, _, hrest⟩
      simp only [List.map_cons, sumListRat, List.length_cons]
      rw [sumFinRat_add, ih hrest]
      -- Show ∑_j ⟨M_{:,j}, q⟩² / ‖q‖² = c using rect_scaled_orthogonal_norm!
      let MT : Fin n → Fin m → Rat := fun j i ↦ M i j
      have hq_term :
          sumFinRat n (fun j ↦ (dotRat m (fun i ↦ M i j) q * dotRat m (fun i ↦ M i j) q) / dotRat m q q) = c := by
        have hrew : ∀ j : Fin n,
            (dotRat m (fun i ↦ M i j) q * dotRat m (fun i ↦ M i j) q) / dotRat m q q =
              (matVecRectRat n m MT q j * matVecRectRat n m MT q j) * (dotRat m q q)⁻¹ := by
          intro j
          have heq : dotRat m (fun i ↦ M i j) q = matVecRectRat n m MT q j := rfl
          rw [heq]; grind only
        rw [sumFinRat_congr n _ _ hrew, sumFinRat_mul_right]
        have hnorm : sumFinRat n (fun j ↦ matVecRectRat n m MT q j * matVecRectRat n m MT q j) =
            c * dotRat m q q := rect_scaled_orthogonal_norm m n c MT horthM q
        rw [hnorm]
        have hne : dotRat m q q ≠ 0 := by grind only
        grind only
      rw [hq_term]
      have hcast : ((rest.length + 1 : Nat) : Rat) = (rest.length : Rat) + 1 := by grind only
      rw [hcast]; grind only
  have hterm2 := hsum_swap_list qs hb
  rw [hterm1, hterm2] at hsum_bound
  have hlen_rat : (qs.length : Rat) ≤ (r : Rat) := by
    exact_mod_cast hlen
  have hstep : ((m : Rat) - (r : Rat)) * c ≤ (m : Rat) * c - (qs.length : Rat) * c := by
    have hdiff : (0 : Rat) ≤ ((r : Rat) - (qs.length : Rat)) * c :=
      Rat.mul_nonneg (by grind only) hc
    grind only
  exact Rat.le_trans hstep hsum_bound

-- ==========================================================================
-- Part 2: Canonical `Fin (2^n) ↔ BoolVec n` Sum Isomorphism (`Int` → `Rat`)
-- ==========================================================================

/-- Canonical binary enumeration `Fin (2^n) → BoolVec n` matching `sumBoolVec` order:
    `< 2^n` maps to `consBool false ...`, `≥ 2^n` maps to `consBool true ...`. -/
def natToBoolVec : (n : Nat) → Fin (2 ^ n) → BoolVec n
  | 0, _ => fun i ↦ Fin.elim0 i
  | n + 1, idx =>
    if h : idx.val < 2 ^ n then
      consBool false (natToBoolVec n ⟨idx.val, h⟩)
    else
      consBool true (natToBoolVec n ⟨idx.val - 2 ^ n, by
        have hlt := idx.isLt
        have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ]; omega
        omega⟩)

theorem natToBoolVec_injective : ∀ (n : Nat) (i j : Fin (2 ^ n)),
    natToBoolVec n i = natToBoolVec n j → i = j
  | 0, i, j, _ => Fin.ext (by have hi := i.isLt; have hj := j.isLt; omega)
  | n + 1, i, j, heq => by
    unfold natToBoolVec at heq
    by_cases hi : i.val < 2 ^ n <;> by_cases hj : j.val < 2 ^ n
    · simp only [hi, hj, ↓reduceDIte] at heq
      have htail : natToBoolVec n ⟨i.val, hi⟩ = natToBoolVec n ⟨j.val, hj⟩ := by
        have := congrArg tailBool heq
        simpa [tailBool_consBool] using this
      have hij := natToBoolVec_injective n _ _ htail
      exact Fin.ext (congrArg (@Fin.val (2 ^ n)) hij)
    · simp only [hi, hj, ↓reduceDIte] at heq
      have h0 := congrFun heq 0
      simp [consBool] at h0
    · simp only [hi, hj, ↓reduceDIte] at heq
      have h0 := congrFun heq 0
      simp [consBool] at h0
    · simp only [hi, hj, ↓reduceDIte] at heq
      have htail : natToBoolVec n ⟨i.val - 2 ^ n, by
          have hlt := i.isLt; have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ]; omega
          omega⟩ = natToBoolVec n ⟨j.val - 2 ^ n, by
          have hlt := j.isLt; have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ]; omega
          omega⟩ := by
        have := congrArg tailBool heq
        simpa [tailBool_consBool] using this
      have hij := natToBoolVec_injective n _ _ htail
      have hsub : i.val - 2 ^ n = j.val - 2 ^ n := congrArg (@Fin.val (2 ^ n)) hij
      exact Fin.ext (by omega)

private theorem natToBoolVec_succ_left (n : Nat) (i : Fin (2 ^ n)) (hlt : i.val < 2 ^ (n + 1)) :
    natToBoolVec (n + 1) ⟨i.val, hlt⟩ = consBool false (natToBoolVec n i) := by
  change (if h : i.val < 2 ^ n then consBool false (natToBoolVec n ⟨i.val, h⟩) else _) = _
  simp only [i.isLt, ↓reduceDIte]

private theorem natToBoolVec_succ_right (n : Nat) (j : Fin (2 ^ n))
    (hlt : 2 ^ n + j.val < 2 ^ (n + 1)) :
    natToBoolVec (n + 1) ⟨2 ^ n + j.val, hlt⟩ = consBool true (natToBoolVec n j) := by
  change (if h : 2 ^ n + j.val < 2 ^ n then _ else consBool true (natToBoolVec n ⟨2 ^ n + j.val - 2 ^ n, _⟩)) = _
  have hge : ¬ (2 ^ n + j.val < 2 ^ n) := by omega
  simp only [hge, ↓reduceDIte]
  have hsub : (⟨2 ^ n + j.val - 2 ^ n, by omega⟩ : Fin (2 ^ n)) = j :=
    Fin.ext (Nat.add_sub_cancel_left (2 ^ n) j.val)
  rw [hsub]

private theorem sumFinRat_cast {a b : Nat} (hab : a = b) (f : Fin a → Rat) :
    sumFinRat a f = sumFinRat b (fun i ↦ f ⟨i.val, by omega⟩) := by
  subst hab; rfl

private theorem sumFinRat_succ_last : ∀ (n : Nat) (f : Fin (n + 1) → Rat),
    sumFinRat (n + 1) f = sumFinRat n (fun i ↦ f ⟨i.val, by omega⟩) + f ⟨n, by omega⟩
  | 0, f => by
    change f 0 + 0 = 0 + f ⟨0, by omega⟩
    have h0 : (⟨0, by omega⟩ : Fin 1) = (0 : Fin 1) := rfl
    rw [h0, Rat.add_zero, Rat.zero_add]
  | n + 1, f => by
    change f 0 + sumFinRat (n + 1) (fun i ↦ f i.succ) =
      (f 0 + sumFinRat n (fun i ↦ f ⟨i.val + 1, by omega⟩)) + f ⟨n + 1, by omega⟩
    rw [sumFinRat_succ_last n (fun i ↦ f i.succ)]
    have h1 : sumFinRat n (fun i ↦ f (⟨i.val, by omega⟩ : Fin (n + 1)).succ) =
        sumFinRat n (fun i ↦ f ⟨i.val + 1, by omega⟩) := rfl
    rw [h1]
    grind only

private theorem sumFinRat_add_split (a : Nat) : ∀ (b : Nat) (f : Fin (a + b) → Rat),
    sumFinRat (a + b) f =
      sumFinRat a (fun i ↦ f ⟨i.val, by omega⟩) +
      sumFinRat b (fun j ↦ f ⟨a + j.val, by omega⟩)
  | 0, f => by
    change sumFinRat a f = sumFinRat a (fun i ↦ f ⟨i.val, by omega⟩) + 0
    rw [Rat.add_zero]
    rfl
  | b + 1, f => by
    have hcast : sumFinRat (a + (b + 1)) f = sumFinRat (a + b + 1) (fun i ↦ f ⟨i.val, by omega⟩) :=
      sumFinRat_cast (Nat.add_assoc a b 1).symm f
    rw [hcast, sumFinRat_succ_last (a + b), sumFinRat_add_split a b (fun k ↦ f ⟨k.val, by omega⟩),
        sumFinRat_succ_last b (fun j ↦ f ⟨a + j.val, by omega⟩)]
    grind only

/-- **Exact `Int`-to-`Rat` Sum Isomorphism**:
    `∑_{idx : Fin (2^n)} (f (natToBoolVec n idx) : ℚ) = (sumBoolVec n f : ℚ)`. -/
theorem sumFinRat_natToBoolVec : ∀ (n : Nat) (f : BoolVec n → Int),
    sumFinRat (2 ^ n) (fun idx ↦ (f (natToBoolVec n idx) : Rat)) = (sumBoolVec n f : Rat)
  | 0, f => by
    change (f (natToBoolVec 0 0) : Rat) + 0 = (f (fun i ↦ Fin.elim0 i) : Rat)
    have hfun : natToBoolVec 0 0 = (fun i ↦ Fin.elim0 i) := rfl
    rw [hfun, Rat.add_zero]
  | n + 1, f => by
    have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ]; omega
    rw [sumFinRat_cast hpow, sumFinRat_add_split (2 ^ n) (2 ^ n)]
    have hleft : sumFinRat (2 ^ n) (fun i ↦ (f (natToBoolVec (n + 1) ⟨i.val, by omega⟩) : Rat)) =
        sumFinRat (2 ^ n) (fun i ↦ (f (consBool false (natToBoolVec n i)) : Rat)) := by
      apply sumFinRat_congr; intro i
      rw [natToBoolVec_succ_left n i]
    have hright : sumFinRat (2 ^ n) (fun j ↦ (f (natToBoolVec (n + 1) ⟨2 ^ n + j.val, by omega⟩) : Rat)) =
        sumFinRat (2 ^ n) (fun j ↦ (f (consBool true (natToBoolVec n j)) : Rat)) := by
      apply sumFinRat_congr; intro j
      rw [natToBoolVec_succ_right n j]
    rw [hleft, hright, sumFinRat_natToBoolVec n (fun u ↦ f (consBool false u)),
        sumFinRat_natToBoolVec n (fun u ↦ f (consBool true u))]
    simp only [sumBoolVec]
    grind only

-- ==========================================================================
-- Part 3: MONOLITHIC END-TO-END CAUCHY-TRACE RANK-r THEOREMS (ALL s ≤ t, m, r)
-- ==========================================================================

/-- Rational `(2^{s*m}) × (2^{t*m})` Cauchy-Trace unfolding matrix indexed by `Fin`. -/
def cauchyTraceUnfoldingRat {F : Type} [CommField F] {s t m : Nat} (hm : 0 < m)
    (enc : GF2mEncoding F m) (α : Fin s → F) (β : Fin t → F)
    (qL : BoolVec (s * m) → Bool) (qR : BoolVec (t * m) → Bool) :
    Fin (2 ^ (s * m)) → Fin (2 ^ (t * m)) → Rat :=
  fun i j ↦
    (rectQuadPhaseMat (s * m) (t * m) qL qR
      (traceBinMat hm enc (rectCauchyMat α β))
      (natToBoolVec (s * m) i) (natToBoolVec (t * m) j) : Rat)

/-- **MONOLITHIC END-TO-END THEOREM (`cauchy_trace_rank_r_frob_lower_bound`)**:
    Zero unlinked bridges! For EVERY field `F`, EVERY `m > 0`, EVERY `s ≤ t`
    (covering BOTH balanced `s = t = K` AND unbalanced `s = K - 2, t = K + 2` cuts!),
    EVERY `𝔽₂`-linear separable `enc : GF2mEncoding F m`, ANY `s + t` pairwise distinct nodes
    `α, β`, ANY diagonal phases `qL, qR`, and EVERY rank-`r` rational factorization `U * V`:
    `((2^{s*m} : ℚ) - (r : ℚ)) * (2^{t*m} : ℚ) ≤ frobSqRectRat (2^{s*m}) (2^{t*m}) M_cauchy (U * V)`.
    When `s + t = 2K` and `W_{K,m} = N^{-1/2} M_cauchy` with `N = 2^{K*m}` and `q = 2^m`,
    dividing both sides by `N` yields `‖W_{K,m} - W_hat‖_F² ≥ N - r` (balanced `s = t = K`)
    and `‖W_{K,m} - W_hat‖_F² ≥ N - q² r` (unbalanced `s = K - 2, t = K + 2`). -/
theorem cauchy_trace_rank_r_frob_lower_bound {F : Type} [CommField F] {s t m : Nat}
    (hm : 0 < m) (hst : s ≤ t)
    (enc : GF2mEncoding F m)
    (α : Fin s → F) (β : Fin t → F)
    (hα : ∀ i j : Fin s, i ≠ j → α i ≠ α j)
    (hβ : ∀ i j : Fin t, i ≠ j → β i ≠ β j)
    (hαβ : ∀ (i : Fin s) (j : Fin t), α i ≠ β j)
    (qL : BoolVec (s * m) → Bool) (qR : BoolVec (t * m) → Bool)
    (r : Nat)
    (U : Fin (2 ^ (s * m)) → Fin r → Rat) (V : Fin r → Fin (2 ^ (t * m)) → Rat) :
    (((2 ^ (s * m) : Nat) : Rat) - (r : Rat)) * ((2 ^ (t * m) : Nat) : Rat) ≤
      frobSqRectRat (2 ^ (s * m)) (2 ^ (t * m))
        (cauchyTraceUnfoldingRat hm enc α β qL qR)
        (rankRFactor (2 ^ (s * m)) (2 ^ (t * m)) r U V) := by
  have hc_nn : (0 : Rat) ≤ ((2 ^ (t * m) : Nat) : Rat) := by
    exact_mod_cast Nat.zero_le (2 ^ (t * m))
  apply rank_r_frob_lower_bound (2 ^ (s * m)) (2 ^ (t * m)) r ((2 ^ (t * m) : Nat) : Rat) hc_nn
  intro i₁ i₂
  unfold cauchyTraceUnfoldingRat
  let fprod : BoolVec (t * m) → Int := fun v ↦
    rectQuadPhaseMat (s * m) (t * m) qL qR (traceBinMat hm enc (rectCauchyMat α β))
      (natToBoolVec (s * m) i₁) v *
    rectQuadPhaseMat (s * m) (t * m) qL qR (traceBinMat hm enc (rectCauchyMat α β))
      (natToBoolVec (s * m) i₂) v
  have hcast_mul : ∀ j : Fin (2 ^ (t * m)),
      (rectQuadPhaseMat (s * m) (t * m) qL qR (traceBinMat hm enc (rectCauchyMat α β))
        (natToBoolVec (s * m) i₁) (natToBoolVec (t * m) j) : Rat) *
      (rectQuadPhaseMat (s * m) (t * m) qL qR (traceBinMat hm enc (rectCauchyMat α β))
        (natToBoolVec (s * m) i₂) (natToBoolVec (t * m) j) : Rat) =
      (fprod (natToBoolVec (t * m) j) : Rat) := by
    intro j; dsimp only [fprod]; grind only
  rw [sumFinRat_congr (2 ^ (t * m)) _ _ hcast_mul, sumFinRat_natToBoolVec (t * m) fprod]
  dsimp only [fprod]
  rw [cauchy_trace_rect_orthogonal hm hst enc α β hα hβ hαβ qL qR]
  by_cases hi : i₁ = i₂
  · subst hi; simp
  · have hne : natToBoolVec (s * m) i₁ ≠ natToBoolVec (s * m) i₂ :=
      fun heq ↦ hi (natToBoolVec_injective (s * m) i₁ i₂ heq)
    simp [hi, hne]

-- ==========================================================================
-- Concrete Zero-Hypothesis End-to-End Instantiations (N = 16, 512, 4096)
-- ==========================================================================

/-- Concrete end-to-end `N = 16` (`GF4`, balanced `s = t = 2`) rank-`r` lower bound:
    `(16 - r) * 16 ≤ ‖M_{2,2} - U * V‖_F²` for EVERY rank-`r` factorization `U * V`! -/
theorem gf4_N16_balanced_rank_r_lower_bound
    (qL qR : BoolVec 4 → Bool) (r : Nat)
    (U : Fin 16 → Fin r → Rat) (V : Fin r → Fin 16 → Rat) :
    ((16 : Rat) - (r : Rat)) * (16 : Rat) ≤
      frobSqRectRat 16 16
        (cauchyTraceUnfoldingRat (by decide : 0 < 2) gf4Encoding
          (fun i : Fin 2 ↦ (⟨i.val, by omega⟩ : GF4))
          (fun j : Fin 2 ↦ (⟨j.val + 2, by omega⟩ : GF4)) qL qR)
        (rankRFactor 16 16 r U V) :=
  cauchy_trace_rank_r_frob_lower_bound (by decide : 0 < 2) (by decide : 2 ≤ 2) gf4Encoding
    (fun i : Fin 2 ↦ (⟨i.val, by omega⟩ : GF4))
    (fun j : Fin 2 ↦ (⟨j.val + 2, by omega⟩ : GF4))
    (by decide) (by decide) (by decide) qL qR r U V

/-- Concrete end-to-end `N = 512` (`GF8`, balanced `s = t = 3`) rank-`r` lower bound:
    `(512 - r) * 512 ≤ ‖M_{3,3} - U * V‖_F²` for EVERY rank-`r` factorization `U * V`! -/
theorem gf8_N512_balanced_rank_r_lower_bound
    (qL qR : BoolVec 9 → Bool) (r : Nat)
    (U : Fin 512 → Fin r → Rat) (V : Fin r → Fin 512 → Rat) :
    ((512 : Rat) - (r : Rat)) * (512 : Rat) ≤
      frobSqRectRat 512 512
        (cauchyTraceUnfoldingRat (by decide : 0 < 3) gf8Encoding
          (fun i : Fin 3 ↦ (⟨i.val, by omega⟩ : GF8))
          (fun j : Fin 3 ↦ (⟨j.val + 3, by omega⟩ : GF8)) qL qR)
        (rankRFactor 512 512 r U V) :=
  cauchy_trace_rank_r_frob_lower_bound (by decide : 0 < 3) (by decide : 3 ≤ 3) gf8Encoding
    (fun i : Fin 3 ↦ (⟨i.val, by omega⟩ : GF8))
    (fun j : Fin 3 ↦ (⟨j.val + 3, by omega⟩ : GF8))
    (by decide) (by decide) (by decide) qL qR r U V

/-- Concrete end-to-end `N = 4096` (`GF8`, unbalanced `s = K - 2 = 2`, `t = K + 2 = 6` cut):
    `((64 : ℚ) - r) * 262144 ≤ ‖M_{4,3,unbal} - U * V‖_F²` for the unnormalized `±1` matrix
    (dividing both sides by `N = 4096` gives `4096 - 64 * r` for `W_{4,3} = 4096^{-1/2} M`). -/
theorem gf8_N4096_unbalanced_K2_rank_r_lower_bound
    (qL : BoolVec 6 → Bool) (qR : BoolVec 18 → Bool) (r : Nat)
    (U : Fin 64 → Fin r → Rat) (V : Fin r → Fin 262144 → Rat) :
    ((64 : Rat) - (r : Rat)) * (262144 : Rat) ≤
      frobSqRectRat 64 262144
        (cauchyTraceUnfoldingRat (by decide : 0 < 3) gf8Encoding
          (fun i : Fin 2 ↦ (⟨i.val, by omega⟩ : GF8))
          (fun j : Fin 6 ↦ (⟨j.val + 2, by omega⟩ : GF8)) qL qR)
        (rankRFactor 64 262144 r U V) :=
  cauchy_trace_rank_r_frob_lower_bound (by decide : 0 < 3) (by decide : 2 ≤ 6) gf8Encoding
    (fun i : Fin 2 ↦ (⟨i.val, by omega⟩ : GF8))
    (fun j : Fin 6 ↦ (⟨j.val + 2, by omega⟩ : GF8))
    (by decide) (by decide) (by decide) qL qR r U V

end GenomicSep
