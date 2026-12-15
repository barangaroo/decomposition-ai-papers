import P2Laws.ToeplitzObstruction

/-!
# Unitary Cayley-Dirac Disagreement Conservation & RoPE Sheaf Endomorphism Law (Stream 4 + Stream 1)

Zero-Mathlib Core-Lean 4.36.0 formalization proving over `Rat`:
1. **Hodge-Dirac Skew-Symmetry (`hodge_dirac_is_skew`):** For ANY incidence/coboundary matrix
   `delta : Fin m -> Fin n -> Rat`, the block Hodge-Dirac operator `D = [[0, -delta^T], [delta, 0]]`
   is skew-symmetric (`D^T = -D`).
2. **Exact Cayley-Dirac Gram Identity (`cayley_dirac_gram_eq`):** For ANY skew-symmetric matrix
   `D` (`D j i = -D i j`) and ANY step size `alpha : Rat`,
     `((I + alpha * D)^T (I + alpha * D))_{i, j} = ((I - alpha * D)^T (I - alpha * D))_{i, j}`.
3. **Exact Single-Step & Arbitrary-Depth Disagreement Energy Conservation
   (`cayley_dirac_norm_conserved`, `cayley_dirac_iterated_norm_conserved`):**
   If `(I + alpha * D) y = (I - alpha * D) x`, then `||y||_2^2 = ||x||_2^2` identically;
   by induction, ANY depth-`T` Cayley-Dirac trajectory satisfies `||x_T||_2^2 = ||x_0||_2^2` for ALL `T >= 0`!
4. **Exact RoPE Sheaf Endomorphism Law (`rope_2x2_commutant_iff`, `rope_2h_sheaf_endomorphism_iff_Ah`):**
   A `2h x 2h` matrix (represented as `h x h` array of `2 x 2` blocks) commutes with the RoPE
   sheaf rotation `bigoplus_{i=1}^h R(c_i, s_i)` (`c_i^2 + s_i^2 = 1`, `s_i != 0`, distinct `c_i`)
   IF AND ONLY IF all off-diagonal blocks vanish and every diagonal `2 x 2` block lies in
   `A_1 = { [[a, -b], [b, a]] }` (i.e., `End_Sheaf(F_RoPE) = A_h`).
-/

namespace P2Laws

private theorem rat_add4 (a b c d : Rat) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [Rat.add_assoc, ← Rat.add_assoc b c d, Rat.add_comm b c, Rat.add_assoc c b d, ← Rat.add_assoc]

private theorem rat_two_eq : (2 : Rat) = 1 + 1 := by
  rw [show (1 : Rat) = ((1 : Int) : Rat) from rfl,
      show (2 : Rat) = ((2 : Int) : Rat) from rfl, ← Rat.intCast_add]
  rfl

/-- Finite sum `sum_{i : Fin n} f i` over `Rat`. -/
def sumFinQ (n : Nat) (f : Fin n → Rat) : Rat :=
  sumNatQ n (fun k => if h : k < n then f ⟨k, h⟩ else 0)

theorem sumFinQ_congr {n : Nat} {f g : Fin n → Rat} (h : ∀ i : Fin n, f i = g i) :
    sumFinQ n f = sumFinQ n g := by
  unfold sumFinQ
  apply sumNatQ_congr
  intro k hk
  simp only [hk, ↓reduceDIte]
  exact h ⟨k, hk⟩

theorem sumFinQ_zero (n : Nat) : sumFinQ n (fun _ => 0) = 0 := by
  unfold sumFinQ
  have h : ∀ m, sumNatQ m (fun _ => (0 : Rat)) = 0 := by
    intro m; induction m with
    | zero => rfl
    | succ q ih => simp only [sumNatQ, ih, Rat.add_zero]
  have hc : sumNatQ n (fun k => if _ : k < n then (0 : Rat) else 0) = sumNatQ n (fun _ => 0) := by
    apply sumNatQ_congr; intro k hk; simp [hk]
  exact hc.trans (h n)

theorem sumFinQ_add {n : Nat} (f g : Fin n → Rat) :
    sumFinQ n (fun i => f i + g i) = sumFinQ n f + sumFinQ n g := by
  unfold sumFinQ
  have hc :
      sumNatQ n (fun k => if h : k < n then f ⟨k, h⟩ + g ⟨k, h⟩ else 0)
      = sumNatQ n (fun k => (if h : k < n then f ⟨k, h⟩ else 0) + (if h : k < n then g ⟨k, h⟩ else 0)) := by
    apply sumNatQ_congr; intro k hk; simp only [hk, ↓reduceDIte]
  rw [hc, sumNatQ_add]

theorem sumFinQ_neg {n : Nat} (f : Fin n → Rat) :
    sumFinQ n (fun i => -f i) = -sumFinQ n f := by
  have h0 : sumFinQ n (fun i => f i + (-f i)) = 0 := by
    rw [sumFinQ_congr (fun i => Rat.add_neg_cancel (f i)), sumFinQ_zero]
  rw [sumFinQ_add] at h0
  have h1 : (-sumFinQ n f) + (sumFinQ n f + sumFinQ n (fun i => -f i)) = (-sumFinQ n f) + 0 :=
    congrArg ((-sumFinQ n f) + ·) h0
  rw [← Rat.add_assoc, Rat.add_comm (-sumFinQ n f), Rat.add_neg_cancel,
      Rat.zero_add, Rat.add_zero] at h1
  exact h1

theorem sumFinQ_mul_left {n : Nat} (c : Rat) (f : Fin n → Rat) :
    sumFinQ n (fun i => c * f i) = c * sumFinQ n f := by
  unfold sumFinQ
  have hgen : ∀ (m : Nat) (g : Nat → Rat), sumNatQ m (fun k => c * g k) = c * sumNatQ m g := by
    intro m g
    induction m with
    | zero => simp [sumNatQ]
    | succ q ih => simp only [sumNatQ, ih, Rat.mul_add]
  have hc : sumNatQ n (fun k => if h : k < n then c * f ⟨k, h⟩ else 0)
          = sumNatQ n (fun k => c * (if h : k < n then f ⟨k, h⟩ else 0)) := by
    apply sumNatQ_congr; intro k hk; simp only [hk, ↓reduceDIte]
  rw [hc, hgen]

theorem sumFinQ_swap {m n : Nat} (f : Fin m → Fin n → Rat) :
    sumFinQ m (fun i => sumFinQ n (fun j => f i j))
    = sumFinQ n (fun j => sumFinQ m (fun i => f i j)) := by
  unfold sumFinQ
  have hgen : ∀ (a b : Nat) (g : Nat → Nat → Rat),
      sumNatQ a (fun i => sumNatQ b (fun j => g i j))
      = sumNatQ b (fun j => sumNatQ a (fun i => g i j)) := by
    intro a b g
    induction a with
    | zero =>
      simp only [sumNatQ]
      induction b with
      | zero => rfl
      | succ q ihq => simp only [sumNatQ, ← ihq, Rat.add_zero]
    | succ k ih =>
      simp only [sumNatQ, ih]
      rw [← sumNatQ_add]
  have hL : sumNatQ m (fun i => if hi : i < m then sumNatQ n (fun j => if hj : j < n then f ⟨i, hi⟩ ⟨j, hj⟩ else 0) else 0)
          = sumNatQ m (fun i => sumNatQ n (fun j => if h : i < m ∧ j < n then f ⟨i, h.1⟩ ⟨j, h.2⟩ else 0)) := by
    apply sumNatQ_congr; intro i hi; simp only [hi, ↓reduceDIte]
    apply sumNatQ_congr; intro j hj; simp only [hj, and_self, ↓reduceDIte]
  have hR : sumNatQ n (fun j => if hj : j < n then sumNatQ m (fun i => if hi : i < m then f ⟨i, hi⟩ ⟨j, hj⟩ else 0) else 0)
          = sumNatQ n (fun j => sumNatQ m (fun i => if h : i < m ∧ j < n then f ⟨i, h.1⟩ ⟨j, h.2⟩ else 0)) := by
    apply sumNatQ_congr; intro j hj; simp only [hj, ↓reduceDIte]
    apply sumNatQ_congr; intro i hi; simp only [hi, and_self, ↓reduceDIte]
  rw [hL, hR, hgen]

/-- Inner product and squared Euclidean norm over `Rat^N`. -/
def dotQ {n : Nat} (u v : Fin n → Rat) : Rat :=
  sumFinQ n (fun i => u i * v i)

def normSqQ {n : Nat} (u : Fin n → Rat) : Rat :=
  dotQ u u

/-- Matrix-vector product `(A v)_i = sum_j A i j * v j`. -/
def matVecQ {m n : Nat} (A : Fin m → Fin n → Rat) (v : Fin n → Rat) : Fin m → Rat :=
  fun i => sumFinQ n (fun j => A i j * v j)

/-- Skew-symmetry predicate `D^T = -D`. -/
def IsSkewQ {n : Nat} (D : Fin n → Fin n → Rat) : Prop :=
  ∀ i j : Fin n, D j i = -D i j

/-- Block Hodge-Dirac operator `[[0, -delta^T], [delta, 0]]` on `Fin (n + m)` is ALWAYS skew-symmetric! -/
def hodgeDirac {m n : Nat} (delta : Fin m → Fin n → Rat) (i j : Fin (n + m)) : Rat :=
  if hi : i.val < n then
    if hj : j.val < n then 0
    else -delta ⟨j.val - n, by omega⟩ ⟨i.val, hi⟩
  else
    if hj : j.val < n then delta ⟨i.val - n, by omega⟩ ⟨j.val, hj⟩
    else 0

theorem hodge_dirac_is_skew {m n : Nat} (delta : Fin m → Fin n → Rat) :
    IsSkewQ (hodgeDirac delta) := by
  intro i j
  unfold hodgeDirac
  by_cases hi : i.val < n <;> by_cases hj : j.val < n
  · simp [hi, hj]
  · simp only [hi, hj, ↓reduceDIte]
    exact (Rat.neg_neg _).symm
  · simp [hi, hj]
  · simp [hi, hj]

/-- Fundamental skew-symmetric quadratic cancellation: `D^T = -D -> <u, D u> = 0`. -/
theorem skew_quad_form_zero {n : Nat} (D : Fin n → Fin n → Rat) (hSkew : IsSkewQ D)
    (u : Fin n → Rat) :
    dotQ u (matVecQ D u) = 0 := by
  have h1 : dotQ u (matVecQ D u) = sumFinQ n (fun i => sumFinQ n (fun j => u i * (D i j * u j))) := by
    unfold dotQ matVecQ
    apply sumFinQ_congr
    intro i
    rw [← sumFinQ_mul_left]
  have hNeg : dotQ u (matVecQ D u) = -dotQ u (matVecQ D u) := by
    calc
      dotQ u (matVecQ D u)
          = sumFinQ n (fun i => sumFinQ n (fun j => u i * (D i j * u j))) := h1
      _ = sumFinQ n (fun j => sumFinQ n (fun i => u i * (D i j * u j))) := sumFinQ_swap _
      _ = sumFinQ n (fun j => sumFinQ n (fun i => -(u j * (D j i * u i)))) := by
        apply sumFinQ_congr; intro j
        apply sumFinQ_congr; intro i
        rw [hSkew i j, Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]
        rw [← Rat.mul_assoc, Rat.mul_comm (u i) (D i j), Rat.mul_assoc (D i j),
            Rat.mul_comm (u i) (u j), ← Rat.mul_assoc, Rat.mul_comm (D i j) (u j),
            Rat.mul_assoc]
      _ = -sumFinQ n (fun j => sumFinQ n (fun i => u j * (D j i * u i))) := by
        rw [← sumFinQ_neg]
        apply sumFinQ_congr; intro j
        exact sumFinQ_neg _
      _ = -dotQ u (matVecQ D u) := by rw [← h1]
  have h2q : dotQ u (matVecQ D u) + dotQ u (matVecQ D u) = 0 := by
    conv => lhs; rhs; rw [hNeg]
    exact Rat.add_neg_cancel _
  have hmul : (2 : Rat) * dotQ u (matVecQ D u) = 0 := by
    rw [rat_two_eq, Rat.add_mul, Rat.one_mul]
    exact h2q
  have h2ne : (2 : Rat) ≠ 0 := by decide
  have hinv := congrArg ((2 : Rat)⁻¹ * ·) hmul
  rw [← Rat.mul_assoc, Rat.inv_mul_cancel _ h2ne, Rat.one_mul, Rat.mul_zero] at hinv
  exact hinv

/-- Exact Cayley-Dirac matrix Gram equality:
    `((I + alpha*D)^T (I + alpha*D))_{i, j} = ((I - alpha*D)^T (I - alpha*D))_{i, j}`
    for ANY skew-symmetric `D` and ANY rational step `alpha`. -/
def cayleyFactor {n : Nat} (D : Fin n → Fin n → Rat) (alpha : Rat) (i j : Fin n) : Rat :=
  (if i = j then 1 else 0) + alpha * D i j

theorem cayley_dirac_gram_eq {n : Nat} (D : Fin n → Fin n → Rat) (hSkew : IsSkewQ D)
    (alpha : Rat) (i j : Fin n) :
    sumFinQ n (fun k => cayleyFactor D alpha k i * cayleyFactor D alpha k j)
    = sumFinQ n (fun k => cayleyFactor D (-alpha) k i * cayleyFactor D (-alpha) k j) := by
  let delta : Fin n → Fin n → Rat := fun a b => if a = b then 1 else 0
  have hSumDelta : ∀ (a : Fin n) (g : Fin n → Rat), sumFinQ n (fun k => delta k a * g k) = g a := by
    intro a g
    have haux : ∀ (m : Nat) (f : Nat → Rat),
        a.val < m → (∀ k, k < m → k ≠ a.val → f k = 0) → sumNatQ m f = f a.val := by
      intro m f ha hzero
      induction m with
      | zero => omega
      | succ q ih =>
        simp only [sumNatQ]
        by_cases hqa : q = a.val
        · have h0 : sumNatQ q f = 0 := by
            have hz : ∀ r, r ≤ q → (∀ k, k < r → f k = 0) → sumNatQ r f = 0 := by
              intro r _ hzr
              induction r with
              | zero => rfl
              | succ t iht =>
                simp only [sumNatQ, hzr t (Nat.lt_succ_self t), Rat.add_zero]
                exact iht (by omega) (fun k hk => hzr k (Nat.lt_succ_of_lt hk))
            exact hz q (Nat.le_refl q) (fun k hk => hzero k (Nat.lt_succ_of_lt hk) (by omega))
          rw [h0, Rat.zero_add, hqa]
        · rw [hzero q (Nat.lt_succ_self q) hqa, Rat.add_zero]
          exact ih (by omega) (fun k hk hne => hzero k (Nat.lt_succ_of_lt hk) hne)
    unfold sumFinQ
    have hres := haux n (fun k => if h : k < n then delta ⟨k, h⟩ a * g ⟨k, h⟩ else 0) a.isLt (by
      intro k hk hne
      simp only [hk, ↓reduceDIte, delta]
      have hfin : (⟨k, hk⟩ : Fin n) ≠ a := fun heq => hne (congrArg Fin.val heq)
      simp [hfin])
    rw [hres]
    simp only [a.isLt, ↓reduceDIte, delta, ↓reduceIte, Rat.one_mul]
  have hCrossZero :
      sumFinQ n (fun k => delta k i * D k j + D k i * delta k j) = 0 := by
    rw [sumFinQ_add, hSumDelta i (fun k => D k j)]
    have hcomm : sumFinQ n (fun k => D k i * delta k j) = sumFinQ n (fun k => delta k j * D k i) := by
      apply sumFinQ_congr; intro k; exact Rat.mul_comm _ _
    rw [hcomm, hSumDelta j (fun k => D k i), hSkew i j, Rat.add_neg_cancel]
  have hExpand : ∀ (s : Rat),
      sumFinQ n (fun k => cayleyFactor D s k i * cayleyFactor D s k j)
      = sumFinQ n (fun k => delta k i * delta k j + (s * s) * (D k i * D k j))
        + s * sumFinQ n (fun k => delta k i * D k j + D k i * delta k j) := by
    intro s
    rw [← sumFinQ_mul_left, ← sumFinQ_add]
    apply sumFinQ_congr
    intro k
    simp only [cayleyFactor, delta]
    let d1 := if k = i then (1 : Rat) else 0
    let d2 := if k = j then (1 : Rat) else 0
    show (d1 + s * D k i) * (d2 + s * D k j)
       = (d1 * d2 + (s * s) * (D k i * D k j)) + s * (d1 * D k j + D k i * d2)
    rw [Rat.add_mul, Rat.mul_add, Rat.mul_add, Rat.mul_add]
    have h1 : d1 * (s * D k j) = s * (d1 * D k j) := by
      rw [← Rat.mul_assoc, Rat.mul_comm d1 s, Rat.mul_assoc]
    have h2 : s * D k i * d2 = s * (D k i * d2) := Rat.mul_assoc _ _ _
    have h3 : s * D k i * (s * D k j) = (s * s) * (D k i * D k j) := by
      rw [Rat.mul_assoc, ← Rat.mul_assoc (D k i) s, Rat.mul_comm (D k i) s,
          Rat.mul_assoc s (D k i), ← Rat.mul_assoc]
    rw [h1, h2, h3, Rat.add_comm (s * (D k i * d2)) ((s * s) * (D k i * D k j))]
    exact rat_add4 (d1 * d2) (s * (d1 * D k j)) ((s * s) * (D k i * D k j)) (s * (D k i * d2))
  rw [hExpand alpha, hExpand (-alpha), hCrossZero, Rat.mul_zero, Rat.mul_zero,
      Rat.add_zero, Rat.add_zero]
  have hSq : (-alpha) * (-alpha) = alpha * alpha := by
    rw [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]
  rw [hSq]

/-- Exact Single-Step Unitary Cayley-Dirac Disagreement Conservation (Stream 4 Theorem RT-2B):
    If `D^T = -D` and `(I + alpha*D) y = (I - alpha*D) x`, then `||y||_2^2 = ||x||_2^2` identically! -/
theorem cayley_dirac_norm_conserved {n : Nat} (D : Fin n → Fin n → Rat) (hSkew : IsSkewQ D)
    (alpha : Rat) (x y : Fin n → Rat)
    (hStep : ∀ i : Fin n, y i + alpha * matVecQ D y i = x i - alpha * matVecQ D x i) :
    normSqQ y = normSqQ x := by
  let u : Fin n → Rat := fun i => y i + x i
  have hDiff : ∀ i : Fin n, y i - x i = -(alpha * matVecQ D u i) := by
    intro i
    have hi := hStep i
    have hLin : matVecQ D u i = matVecQ D y i + matVecQ D x i := by
      unfold matVecQ u
      rw [← sumFinQ_add]
      apply sumFinQ_congr
      intro j
      exact Rat.mul_add _ _ _
    rw [hLin, Rat.mul_add]
    let a := alpha * matVecQ D y i
    let b := alpha * matVecQ D x i
    have h1 : (y i + a) + (-x i + -a) = (x i - b) + (-x i + -a) :=
      congrArg (· + (-x i + -a)) hi
    have hL : (y i + a) + (-x i + -a) = y i - x i := by
      rw [rat_add4 (y i) a (-x i) (-a), Rat.add_neg_cancel, Rat.add_zero, ← Rat.sub_eq_add_neg]
    have hR : (x i - b) + (-x i + -a) = -(a + b) := by
      rw [Rat.sub_eq_add_neg, rat_add4 (x i) (-b) (-x i) (-a), Rat.add_neg_cancel, Rat.zero_add,
          Rat.add_comm (-b) (-a), ← Rat.neg_add]
    rw [hL, hR] at h1
    exact h1
  have hDotDiff : dotQ u (fun i => y i - x i) = normSqQ y - normSqQ x := by
    unfold normSqQ dotQ u
    dsimp only
    rw [Rat.sub_eq_add_neg, ← sumFinQ_neg, ← sumFinQ_add]
    apply sumFinQ_congr
    intro i
    rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.mul_add, Rat.mul_add, Rat.mul_neg, Rat.mul_neg,
        Rat.mul_comm (x i) (y i)]
    rw [rat_add4 (y i * y i) (-(y i * x i)) (y i * x i) (-(x i * x i))]
    rw [Rat.add_assoc, ← Rat.add_assoc (y i * x i), Rat.add_neg_cancel, Rat.zero_add]
  have hDotZero : dotQ u (fun i => y i - x i) = 0 := by
    have h1 : dotQ u (fun i => y i - x i) = -alpha * dotQ u (matVecQ D u) := by
      unfold dotQ
      dsimp only
      rw [← sumFinQ_mul_left]
      apply sumFinQ_congr
      intro i
      rw [hDiff i, Rat.mul_neg, Rat.neg_mul, ← Rat.mul_assoc, Rat.mul_comm (u i) alpha,
          Rat.mul_assoc]
    rw [h1, skew_quad_form_zero D hSkew u, Rat.mul_zero]
  rw [hDotDiff] at hDotZero
  have hFinal := congrArg (· + normSqQ x) hDotZero
  rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_comm (-normSqQ x), Rat.add_neg_cancel,
      Rat.add_zero, Rat.zero_add] at hFinal
  exact hFinal

/-- Arbitrary-Depth `T`-Step Unitary Cayley-Dirac Conservation (Overcoming Deep Sheaf Decay):
    For ALL depths `T >= 0`, `||x_T||_2^2 = ||x_0||_2^2` identically! -/
theorem cayley_dirac_iterated_norm_conserved {n : Nat} (D : Fin n → Fin n → Rat) (hSkew : IsSkewQ D)
    (alpha : Rat) (traj : Nat → Fin n → Rat)
    (hSteps : ∀ t : Nat, ∀ i : Fin n,
      traj (t + 1) i + alpha * matVecQ D (traj (t + 1)) i = traj t i - alpha * matVecQ D (traj t) i)
    (T : Nat) :
    normSqQ (traj T) = normSqQ (traj 0) := by
  induction T with
  | zero => rfl
  | succ t ih =>
    rw [cayley_dirac_norm_conserved D hSkew alpha (traj t) (traj (t + 1)) (hSteps t), ih]

-- =========================================================================
-- Exact RoPE Sheaf Endomorphism Theorem: End_Sheaf(F_RoPE) = A_h
-- =========================================================================

structure QMat2 where
  m00 : Rat
  m01 : Rat
  m10 : Rat
  m11 : Rat
  deriving DecidableEq

def QMat2.mul (A B : QMat2) : QMat2 :=
  { m00 := A.m00 * B.m00 + A.m01 * B.m10
    m01 := A.m00 * B.m01 + A.m01 * B.m11
    m10 := A.m10 * B.m00 + A.m11 * B.m10
    m11 := A.m10 * B.m01 + A.m11 * B.m11 }

def QMat2.rot (c s : Rat) : QMat2 := ⟨c, -s, s, c⟩
def QMat2.zero : QMat2 := ⟨0, 0, 0, 0⟩
def QMat2.isComplexScalar (B : QMat2) : Prop := B.m00 = B.m11 ∧ B.m10 = -B.m01

private theorem rat_eq_zero_of_mul_ne {k x : Rat} (hk : k ≠ 0) (h : k * x = 0) : x = 0 := by
  have h1 := congrArg (k⁻¹ * ·) h
  rw [← Rat.mul_assoc, Rat.inv_mul_cancel k hk, Rat.one_mul, Rat.mul_zero] at h1
  exact h1

/-- Exact 2x2 RoPE Commutant Equivalence:
    For any rotation `R(c, s)` with `s != 0`, `B * R(c, s) = R(c, s) * B <-> B in A_1`! -/
theorem rope_2x2_commutant_iff (B : QMat2) (c s : Rat) (hs : s ≠ 0) :
    QMat2.mul B (QMat2.rot c s) = QMat2.mul (QMat2.rot c s) B ↔ B.isComplexScalar := by
  constructor
  · intro h
    have h00 : B.m00 * c + B.m01 * s = c * B.m00 + (-s) * B.m10 := congrArg QMat2.m00 h
    have h01 : B.m00 * (-s) + B.m01 * c = c * B.m01 + (-s) * B.m11 := congrArg QMat2.m01 h
    have h1 : s * (B.m01 + B.m10) = 0 := by
      rw [Rat.mul_comm c B.m00, Rat.neg_mul] at h00
      have hsub := congrArg (fun t => t + (-(B.m00 * c) + s * B.m10)) h00
      have hL : (B.m00 * c + B.m01 * s) + (-(B.m00 * c) + s * B.m10) = s * (B.m01 + B.m10) := by
        rw [rat_add4, Rat.add_neg_cancel, Rat.zero_add, Rat.mul_comm B.m01 s, ← Rat.mul_add]
      have hR : (B.m00 * c + -(s * B.m10)) + (-(B.m00 * c) + s * B.m10) = 0 := by
        rw [rat_add4, Rat.add_neg_cancel, Rat.zero_add, Rat.add_comm, Rat.add_neg_cancel]
      rw [hL, hR] at hsub
      exact hsub
    have h2 : s * (B.m11 - B.m00) = 0 := by
      rw [Rat.mul_comm c B.m01, Rat.mul_neg, Rat.neg_mul] at h01
      have hsub := congrArg (fun t => t + (s * B.m11 + -(B.m01 * c))) h01
      have hL : (-(B.m00 * s) + B.m01 * c) + (s * B.m11 + -(B.m01 * c)) = s * (B.m11 - B.m00) := by
        rw [rat_add4, Rat.add_neg_cancel, Rat.add_zero, Rat.add_comm, Rat.mul_comm B.m00 s,
            Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_neg]
      have hR : (B.m01 * c + -(s * B.m11)) + (s * B.m11 + -(B.m01 * c)) = 0 := by
        rw [Rat.add_comm (s * B.m11) (-(B.m01 * c)), rat_add4, Rat.add_neg_cancel, Rat.zero_add,
            Rat.add_comm, Rat.add_neg_cancel]
      rw [hL, hR] at hsub
      exact hsub
    have hb10 : B.m01 + B.m10 = 0 := rat_eq_zero_of_mul_ne hs h1
    have hd00 : B.m11 - B.m00 = 0 := rat_eq_zero_of_mul_ne hs h2
    constructor
    · have := congrArg (· + B.m00) hd00
      rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_comm (-B.m00), Rat.add_neg_cancel,
          Rat.add_zero, Rat.zero_add] at this
      exact this.symm
    · have := congrArg ((-B.m01) + ·) hb10
      rw [← Rat.add_assoc, Rat.add_comm (-B.m01), Rat.add_neg_cancel, Rat.zero_add,
          Rat.add_zero] at this
      exact this
  · rintro ⟨hdiag, hoff⟩
    cases B with
    | mk b00 b01 b10 b11 =>
      simp only at hdiag hoff
      subst hdiag
      subst hoff
      simp only [QMat2.mul, QMat2.rot]
      congr 1
      · rw [Rat.mul_comm b00 c, Rat.mul_comm b01 s, Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]
      · rw [Rat.mul_neg, Rat.neg_mul, Rat.mul_comm b00 s, Rat.mul_comm b01 c, Rat.add_comm]
      · rw [Rat.neg_mul, Rat.mul_neg, Rat.mul_comm b01 c, Rat.mul_comm b00 s, Rat.add_comm]
      · rw [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg, Rat.mul_comm b01 s, Rat.mul_comm b00 c,
            Rat.add_comm]

/-- Off-diagonal block vanishing lemma: if `R(c_i, s_i) * X = X * R(c_j, s_j)` with
    `c_i^2 + s_i^2 = 1`, `c_j^2 + s_j^2 = 1`, and `c_i != c_j`, then `X = 0`! -/
theorem rope_offdiag_block_zero (X : QMat2) (ci si cj sj : Rat)
    (hi : ci * ci + si * si = 1) (hj : cj * cj + sj * sj = 1) (hne : ci ≠ cj)
    (hComm : QMat2.mul (QMat2.rot ci si) X = QMat2.mul X (QMat2.rot cj sj)) :
    X = QMat2.zero := by
  have hRiInv : QMat2.mul (QMat2.rot ci (-si)) (QMat2.rot ci si) = ⟨1, 0, 0, 1⟩ := by
    simp only [QMat2.mul, QMat2.rot]
    congr 1
    · rw [Rat.neg_neg]; exact hi
    · rw [Rat.mul_neg, Rat.neg_neg, Rat.mul_comm si ci, Rat.add_comm, Rat.add_neg_cancel]
    · rw [Rat.neg_mul, Rat.mul_comm ci si, Rat.add_comm, Rat.add_neg_cancel]
    · rw [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg, Rat.add_comm]; exact hi
  have hRjInv : QMat2.mul (QMat2.rot cj sj) (QMat2.rot cj (-sj)) = ⟨1, 0, 0, 1⟩ := by
    simp only [QMat2.mul, QMat2.rot]
    congr 1
    · rw [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]; exact hj
    · rw [Rat.neg_neg, Rat.neg_mul, Rat.mul_comm sj cj, Rat.add_neg_cancel]
    · rw [Rat.mul_comm sj cj, Rat.mul_neg, Rat.add_neg_cancel]
    · rw [Rat.neg_neg, Rat.add_comm]; exact hj
  have hAssoc : ∀ A B C : QMat2, QMat2.mul (QMat2.mul A B) C = QMat2.mul A (QMat2.mul B C) := by
    intro ⟨a0, a1, a2, a3⟩ ⟨b0, b1, b2, b3⟩ ⟨c0, c1, c2, c3⟩
    unfold QMat2.mul
    simp only [Rat.add_mul, Rat.mul_add, Rat.mul_assoc]
    congr 1 <;> exact rat_add4 _ _ _ _
  have hIdL : ∀ A : QMat2, QMat2.mul ⟨1, 0, 0, 1⟩ A = A := by
    intro ⟨a0, a1, a2, a3⟩; unfold QMat2.mul
    simp only [Rat.one_mul, Rat.zero_mul, Rat.add_zero, Rat.zero_add]
  have hIdR : ∀ A : QMat2, QMat2.mul A ⟨1, 0, 0, 1⟩ = A := by
    intro ⟨a0, a1, a2, a3⟩; unfold QMat2.mul
    simp only [Rat.mul_one, Rat.mul_zero, Rat.add_zero, Rat.zero_add]
  have hConj : QMat2.mul (QMat2.rot ci (-si)) X = QMat2.mul X (QMat2.rot cj (-sj)) := by
    calc
      QMat2.mul (QMat2.rot ci (-si)) X
          = QMat2.mul (QMat2.rot ci (-si)) (QMat2.mul X ⟨1, 0, 0, 1⟩) := by rw [hIdR]
      _ = QMat2.mul (QMat2.rot ci (-si)) (QMat2.mul X (QMat2.mul (QMat2.rot cj sj) (QMat2.rot cj (-sj)))) := by
          rw [hRjInv]
      _ = QMat2.mul (QMat2.rot ci (-si)) (QMat2.mul (QMat2.mul X (QMat2.rot cj sj)) (QMat2.rot cj (-sj))) := by
          rw [← hAssoc X]
      _ = QMat2.mul (QMat2.mul (QMat2.rot ci (-si)) (QMat2.mul X (QMat2.rot cj sj))) (QMat2.rot cj (-sj)) := by
          rw [← hAssoc]
      _ = QMat2.mul (QMat2.mul (QMat2.rot ci (-si)) (QMat2.mul (QMat2.rot ci si) X)) (QMat2.rot cj (-sj)) := by
          rw [hComm]
      _ = QMat2.mul (QMat2.mul (QMat2.mul (QMat2.rot ci (-si)) (QMat2.rot ci si)) X) (QMat2.rot cj (-sj)) := by
          rw [← hAssoc (QMat2.rot ci (-si))]
      _ = QMat2.mul X (QMat2.rot cj (-sj)) := by rw [hRiInv, hIdL]
  have h2diff : (2 : Rat) * (ci - cj) ≠ 0 := by
    intro h0
    have h2ne : (2 : Rat) ≠ 0 := by decide
    have hsub0 := rat_eq_zero_of_mul_ne h2ne h0
    have heq := congrArg (· + cj) hsub0
    rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_comm (-cj), Rat.add_neg_cancel,
        Rat.add_zero, Rat.zero_add] at heq
    exact hne heq
  have hSolve : ∀ (u v w : Rat),
      ci * u + (-si) * v = u * cj + w * sj →
      ci * u + si * v = u * cj + w * (-sj) →
      u = 0 := by
    intro u v w hA hB
    have hSum : (ci * u + (-si) * v) + (ci * u + si * v) = (u * cj + w * sj) + (u * cj + w * (-sj)) := by
      rw [hA, hB]
    have hL : (ci * u + (-si) * v) + (ci * u + si * v) = (2 : Rat) * ci * u := by
      rw [rat_add4, Rat.neg_mul, Rat.add_comm (-(si * v)), Rat.add_neg_cancel, Rat.add_zero,
          rat_two_eq, Rat.add_mul, Rat.one_mul, Rat.add_mul]
    have hR : (u * cj + w * sj) + (u * cj + w * (-sj)) = (2 : Rat) * cj * u := by
      rw [rat_add4, Rat.mul_neg, Rat.add_neg_cancel, Rat.add_zero, Rat.mul_comm u cj,
          rat_two_eq, Rat.add_mul, Rat.one_mul, Rat.add_mul]
    rw [hL, hR] at hSum
    have h0 : (2 : Rat) * (ci - cj) * u = 0 := by
      rw [Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_neg, Rat.add_mul, Rat.neg_mul]
      have := congrArg (· + -((2 : Rat) * cj * u)) hSum
      rw [Rat.add_neg_cancel] at this
      exact this
    exact rat_eq_zero_of_mul_ne h2diff h0
  cases X with
  | mk x00 x01 x10 x11 =>
    have e00 := congrArg QMat2.m00 hComm
    have e01 := congrArg QMat2.m01 hComm
    have e10 := congrArg QMat2.m10 hComm
    have e11 := congrArg QMat2.m11 hComm
    have c00 := congrArg QMat2.m00 hConj
    have c01 := congrArg QMat2.m01 hConj
    have c10 := congrArg QMat2.m10 hConj
    have c11 := congrArg QMat2.m11 hConj
    simp only [QMat2.mul, QMat2.rot, Rat.neg_neg] at e00 e01 e10 e11 c00 c01 c10 c11
    have hx00 : x00 = 0 := hSolve x00 x10 x01 e00 c00
    have hx01 : x01 = 0 := by
      apply hSolve x01 x11 (-x00)
      · rw [Rat.add_comm (x00 * (-sj)) (x01 * cj), Rat.mul_neg, ← Rat.neg_mul] at e01
        exact e01
      · rw [Rat.add_comm (x00 * sj) (x01 * cj)] at c01
        rw [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]
        exact c01
    have hx10 : x10 = 0 := by
      apply hSolve x10 (-x00) x11
      · rw [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg, Rat.add_comm (ci * x10) (si * x00)]; exact e10
      · rw [Rat.mul_neg, ← Rat.neg_mul, Rat.add_comm (ci * x10) ((-si) * x00)]; exact c10
    have hx11 : x11 = 0 := by
      rw [hx01, hx10, Rat.mul_zero, Rat.zero_mul, Rat.zero_add, Rat.zero_add] at e11 c11
      apply hSolve x11 0 0
      · simpa only [Rat.mul_zero, Rat.zero_mul, Rat.add_zero] using e11
      · simpa only [Rat.mul_zero, Rat.zero_mul, Rat.add_zero] using c11
    simp only [QMat2.zero, hx00, hx01, hx10, hx11]

/-- Exact Full `2h x 2h` RoPE Sheaf Endomorphism Theorem (`End_Sheaf(F_RoPE) = A_h`):
    A block matrix `M : Fin h -> Fin h -> QMat2` commutes with `bigoplus_i R(c_i, s_i)`
    (with unit rotations `c_i^2 + s_i^2 = 1`, `s_i != 0`, and distinct cosines `c_i != c_j`)
    IF AND ONLY IF every off-diagonal block vanishes and every diagonal block lies in `A_1`! -/
theorem rope_2h_sheaf_endomorphism_iff_Ah {h : Nat}
    (c s : Fin h → Rat)
    (hUnit : ∀ i : Fin h, c i * c i + s i * s i = 1)
    (hSinNe : ∀ i : Fin h, s i ≠ 0)
    (hCosInj : ∀ i j : Fin h, i ≠ j → c i ≠ c j)
    (M : Fin h → Fin h → QMat2) :
    (∀ i j : Fin h, QMat2.mul (QMat2.rot (c i) (s i)) (M i j) = QMat2.mul (M i j) (QMat2.rot (c j) (s j)))
    ↔ ((∀ i j : Fin h, i ≠ j → M i j = QMat2.zero) ∧ (∀ i : Fin h, (M i i).isComplexScalar)) := by
  constructor
  · intro hComm
    refine ⟨?_, ?_⟩
    · intro i j hne
      exact rope_offdiag_block_zero (M i j) (c i) (s i) (c j) (s j)
        (hUnit i) (hUnit j) (hCosInj i j hne) (hComm i j)
    · intro i
      exact (rope_2x2_commutant_iff (M i i) (c i) (s i) (hSinNe i)).1 (hComm i i).symm
  · rintro ⟨hOff, hDiag⟩ i j
    by_cases hij : i = j
    · subst hij
      exact ((rope_2x2_commutant_iff (M i i) (c i) (s i) (hSinNe i)).2 (hDiag i)).symm
    · rw [hOff i j hij]
      unfold QMat2.mul QMat2.zero QMat2.rot
      simp

end P2Laws
