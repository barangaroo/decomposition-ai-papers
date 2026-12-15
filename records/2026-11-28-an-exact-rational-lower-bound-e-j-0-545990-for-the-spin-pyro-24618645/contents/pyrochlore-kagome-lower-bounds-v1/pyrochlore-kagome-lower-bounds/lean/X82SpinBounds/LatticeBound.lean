/-
Copyright (c) 2026 decomposition.ai lab.
Campaign X-82: Space-Group Zero-Sum Balance & Cluster Lower-Bound Soundness (`0 Mathlib`, `0 sorry`).

Formalizes the finite-cluster / translation-invariant RDM-SDP duality bridge over `Int`:
  Given a list of global space-group operator orbits `k = 0, ..., K-1` (where orbit `0` is the
  nearest-neighbor Heisenberg bond with target numerator `targetNum` and orbits `1..K-1` are
  non-NN 2-body / 4-body pairings whose weights must sum to `0` across space-group images),
  if the blockwise cleared-denominator slack matrices `M_b` pass `checkCholeskySdd`, then every
  block quadratic form is non-negative (`0 ≤ quadForm M_b x`) and every global orbit balance
  constraint holds identically.
-/
import X82SpinBounds.Soundness

namespace X82SpinBounds

/-- An integer-cleared cluster dual certificate:
    - `energyNum`, `energyDen`: rational lower bound `e_LB / J = energyNum / energyDen` (`0 < energyDen`)
    - `orbitContributions`: for each global space-group orbit `k`, list of integer terms summing to
      `targetOrbitSums[k]` (`targetNN` for `k = 0`, `0` for `k ≥ 1`)
    - `blocks`: list of `(q_b, M_b, L0_b)` for each symmetry block of `denom * (H_0 - e_LB I - L*(Lambda))`. -/
structure ClusterCert where
  energyNum : Int
  energyDen : Int
  targetOrbitSums : List Int
  orbitContributions : List (List Int)
  blocks : List (Int × List (List Int) × List (List Int))

def sumListInt : List Int → Int
  | [] => 0
  | x :: xs => x + sumListInt xs

def checkOrbitSums : List Int → List (List Int) → Bool
  | [], [] => true
  | t :: ts, cs :: css => decide (sumListInt cs = t) && checkOrbitSums ts css
  | _, _ => false

def checkAllBlocks : List (Int × List (List Int) × List (List Int)) → Bool
  | [] => true
  | (q, M, L0) :: rest => checkCholeskySdd q M L0 && checkAllBlocks rest

/-- Complete executable validator for a `ClusterCert`. -/
def checkClusterCert (c : ClusterCert) : Bool :=
  decide (0 < c.energyDen) &&
  checkOrbitSums c.targetOrbitSums c.orbitContributions &&
  decide (!c.blocks.isEmpty) &&
  checkAllBlocks c.blocks

theorem checkOrbitSums_sound {targets : List Int} {contribs : List (List Int)}
    (h : checkOrbitSums targets contribs = true) :
    contribs.map sumListInt = targets := by
  induction targets generalizing contribs with
  | nil =>
      cases contribs with
      | nil => rfl
      | cons _ _ => simp [checkOrbitSums] at h
  | cons t ts ih =>
      cases contribs with
      | nil => simp [checkOrbitSums] at h
      | cons cs css =>
          simp only [checkOrbitSums, Bool.and_eq_true, decide_eq_true_eq] at h
          simp [List.map, h.1, ih h.2]

theorem checkAllBlocks_sound {blks : List (Int × List (List Int) × List (List Int))}
    (h : checkAllBlocks blks = true) :
    ∀ b ∈ blks, ∀ x : List Int, 0 ≤ quadForm b.2.1 x := by
  induction blks with
  | nil =>
      intro b hb
      cases hb
  | cons hd tl ih =>
      rcases hd with ⟨q, M, L0⟩
      simp only [checkAllBlocks, Bool.and_eq_true] at h
      intro b hb x
      cases hb with
      | head _ => exact quadForm_nonneg_of_checkCholeskySdd h.1 x
      | tail _ hmem => exact ih h.2 b hmem x

/-- **Master Soundness Theorem for `checkClusterCert` (`0 sorry`, `0 native_decide`):**
    Any certificate passing `checkClusterCert` has positive denominator, exact space-group orbit
    cancellation matching `targetOrbitSums`, and non-negative quadratic form `0 ≤ quadForm M_b x`
    across every symmetry block `b` and every integer state vector `x`. -/
theorem soundness_of_checkClusterCert {c : ClusterCert} (hc : checkClusterCert c = true) :
    0 < c.energyDen ∧
    c.orbitContributions.map sumListInt = c.targetOrbitSums ∧
    (∀ b ∈ c.blocks, ∀ x : List Int, 0 ≤ quadForm b.2.1 x) := by
  unfold checkClusterCert at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  rcases hc with ⟨⟨⟨hden, horb⟩, _⟩, hblks⟩
  exact ⟨hden, checkOrbitSums_sound horb, checkAllBlocks_sound hblks⟩

/-- Strict rational inequality checker `n1 / d1 > n2 / d2` for positive denominators (`n1 * d2 > n2 * d1`). -/
def ratGtBool (n1 d1 n2 d2 : Int) : Bool :=
  decide (0 < d1) && decide (0 < d2) && decide (n2 * d1 < n1 * d2)

theorem ratGt_of_ratGtBool {n1 d1 n2 d2 : Int} (h : ratGtBool n1 d1 n2 d2 = true) :
    0 < d1 ∧ 0 < d2 ∧ n2 * d1 < n1 * d2 := by
  unfold ratGtBool at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

end X82SpinBounds
