import ObsfN4Global.AlgebraicN4
import Mathlib.Analysis.Matrix.PosDef

/-!
# Soundness and Global Assembly for Theorem A (`OBS-F` Exact Global Optimality at `N = 4`)

This module proves in Lean 4 (with zero `sorry`, zero `native_decide`, standard axioms only):
1. `posSemidef_gram_factor_5`: Every real `5 × 5` positive semidefinite matrix `Q` factors as
   `Q = Bᵀ B`, yielding exact Euclidean realizations in `ℝ^d` for every `d ≥ 5`.
2. `rank5_box_cert_sound`: Soundness of the Rank-`≤ 5` Fixed-`P` Affine-`f` Box Certificate
   used on all `3,592` interior rank-5 boxes in `certificates/theorem_a_interior_boxes.json`.
3. `bernstein_cone_cert_sound`: Soundness of the exact Bernstein Two-Endpoint Rank-`≤ 5`
   Cone Certificate used on all `491 + 393 = 884` local collar cones in
   `certificates/theorem_a_collars.json` covering `B_∞(h_A, 5/64) \ {h_A}` and
   `B_∞(h_B, 5/64) \ {h_B}`.
4. `collar_covered_by_8_faces`: Exact geometric lemma showing every `h ∈ B_∞(h*, ρ) \ {h*}`
   lies on a ray `h* + τ ρ (u + η)` with `τ ∈ (0, 1]` through one of the 8 faces of `∂[-1, 1]⁴`.
5. `theorem_a_global_optimality_assembly`: Master global uniqueness theorem combining:
   - Lean-verified twin upper bounds (`obsf_n4_twin_upper_bounds`),
   - Lean-verified exterior exclusion (`exterior_4096_excluded`),
   - Lean-verified strict gap `C_4^{OBS-F} < q^* = 155851 / 5000000` (`C4_lt_qStar`),
   - Explicit finite-cover hypotheses (checked by the two independent zero-float verifiers),
   - Explicit 6-point `1`-smooth convex interpolation hypothesis `Interpolable5D d`
     (Taylor–Hendrickx–Glineur 2017, Theorem 4).
-/

namespace ObsfN4Global

open scoped BigOperators
open Matrix

/-! ## 1. Discrete Cocoercive Trajectories in `ℝ^d` (`d ≥ 5`) & Gram Realization -/

/-- A discrete 6-node 4-step gradient descent trajectory `(z, g, fval)` in `ℝ^d`
    satisfying all `36` (`30` non-diagonal) pairwise `1`-smooth convex cocoercivity inequalities,
    normalized with `z 0 = 0`, `g 0 = 0`, `fval 0 = 0`, and `‖z 1‖² = 1`. -/
structure DiscreteCocoercive5D {d : Nat} (h : Fin 4 → ℝ)
    (z g : Fin 6 → Fin d → ℝ) (fval : Fin 6 → ℝ) : Prop where
  z0_eq : z 0 = 0
  g0_eq : g 0 = 0
  f0_eq : fval 0 = 0
  norm_z1 : normSq (z 1) = 1
  gd_step : ∀ m : Fin 4,
    z m.succ.succ = fun r => z m.castSucc.succ r - h m * g m.castSucc.succ r
  cocoercive : ∀ i j : Fin 6,
    (0 : ℝ) ≤ fval i - fval j - dot (g j) (fun r => z i r - z j r) -
      (1 / 2 : ℝ) * normSq (fun r => g i r - g j r)

/-- Exact Gram factorization `Q a c = ∑ s : Fin 5, B s a * B s c` for any `5 × 5` real PSD matrix. -/
lemma posSemidef_gram_factor_5 (Q : Matrix (Fin 5) (Fin 5) ℝ) (hQ : Q.PosSemidef) :
    ∃ B : Fin 5 → Fin 5 → ℝ, ∀ a c : Fin 5, Q a c = ∑ s : Fin 5, B s a * B s c := by
  classical
  let U : Matrix (Fin 5) (Fin 5) ℝ := hQ.1.eigenvectorUnitary
  let lam : Fin 5 → ℝ := hQ.1.eigenvalues
  let sqD : Matrix (Fin 5) (Fin 5) ℝ := Matrix.diagonal (fun s => Real.sqrt (lam s))
  let Bmat : Matrix (Fin 5) (Fin 5) ℝ := sqD * Uᵀ
  have hspec : Q = U * Matrix.diagonal lam * Uᵀ := by
    have hs := hQ.1.spectral_theorem
    simpa [U, lam, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
           Matrix.conjTranspose_eq_transpose_of_trivial] using hs
  have hsq : sqD * sqD = Matrix.diagonal lam := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; funext s
    exact Real.mul_self_sqrt (hQ.eigenvalues_nonneg s)
  have hBtB : Bmatᵀ * Bmat = Q := by
    calc
      Bmatᵀ * Bmat = (sqD * Uᵀ)ᵀ * (sqD * Uᵀ) := rfl
      _ = U * sqDᵀ * (sqD * Uᵀ) := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
      _ = U * sqD * (sqD * Uᵀ) := by rw [Matrix.diagonal_transpose]
      _ = U * (sqD * sqD) * Uᵀ := by simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal lam * Uᵀ := by rw [hsq]
      _ = Q := hspec.symm
  refine ⟨fun s a => Bmat s a, fun a c => ?_⟩
  have hEntry := congr_arg (fun M : Matrix (Fin 5) (Fin 5) ℝ => M a c) hBtB.symm
  simpa [Matrix.mul_apply, Matrix.transpose_apply] using hEntry

/-- Realize any rank-`≤ 5` lifted Gram matrix `P = U Q Uᵀ` (`Q ≽ 0`, `P 0 0 = 1`) as a
    discrete 4-step GD trajectory `(z, g)` in `ℝ^d` (`d ≥ 5`), with exact quadratic trace identity. -/
theorem gram_to_discrete_cocoercive {d : Nat} (hd : 5 ≤ d) (h : Fin 4 → ℝ)
    (Q : Matrix (Fin 5) (Fin 5) ℝ) (hQ : Q.PosSemidef)
    (U : Fin 6 → Fin 5 → ℝ) (fval : Fin 6 → ℝ) (hf0 : fval 0 = 0)
    (hP00 : (∑ p : Fin 5, ∑ q : Fin 5, U 0 p * Q p q * U 0 q) = 1)
    (hslack : ∀ i j : Fin 6,
      (0 : ℝ) ≤ fval i - fval j -
        (1 / 2 : ℝ) * ∑ a : Fin 6, ∑ c : Fin 6,
          pepTwoM h i j a c * (∑ p : Fin 5, ∑ q : Fin 5, U a p * Q p q * U c q)) :
    ∃ (z g : Fin 6 → Fin d → ℝ), DiscreteCocoercive5D h z g fval := by
  rcases posSemidef_gram_factor_5 Q hQ with ⟨B, hB⟩
  let v5 : Fin 5 → Fin d → ℝ := fun p r => if hr : r.val < 5 then B ⟨r.val, hr⟩ p else 0
  have hv5_dot : ∀ p q : Fin 5, dot (v5 p) (v5 q) = Q p q := by
    intro p q
    rw [hB p q]
    unfold dot
    let emb : Fin 5 ↪ Fin d := ⟨fun s => ⟨s.val, lt_of_lt_of_le s.isLt hd⟩,
      fun s₁ s₂ hs => Fin.ext (by simpa using congr_arg Fin.val hs)⟩
    have hsub : ∑ r : Fin d, v5 p r * v5 q r =
        ∑ r ∈ Finset.univ.image emb, v5 p r * v5 q r := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro r _ hnot
      have hge : ¬ r.val < 5 := by
        intro hlt
        apply hnot
        exact Finset.mem_image.mpr ⟨⟨r.val, hlt⟩, Finset.mem_univ _, by ext; rfl⟩
      simp [v5, hge]
    rw [hsub, Finset.sum_image (fun a _ b _ h => emb.injective h)]
    apply Finset.sum_congr rfl
    intro s _
    change (if hr : s.val < 5 then B ⟨s.val, hr⟩ p else 0) *
        (if hr : s.val < 5 then B ⟨s.val, hr⟩ q else 0) = B s p * B s q
    simp only [s.isLt, ↓reduceDIte, Fin.eta]
  let b : Fin 6 → Fin d → ℝ := fun a => linComb (U a) v5
  have hb_dot : ∀ a c : Fin 6,
      dot (b a) (b c) = ∑ p : Fin 5, ∑ q : Fin 5, U a p * Q p q * U c q := by
    intro a c
    dsimp [b]
    rw [dot_linComb]
    apply Finset.sum_congr rfl; intro p _
    apply Finset.sum_congr rfl; intro q _
    rw [hv5_dot p q]; ring
  let z : Fin 6 → Fin d → ℝ := fun i => linComb (pepX h i) b
  let g : Fin 6 → Fin d → ℝ := fun i => linComb (pepG i) b
  refine ⟨z, g, ?_⟩
  refine {
    z0_eq := by ext r; unfold z linComb pepX; simp
    g0_eq := by ext r; unfold g linComb pepG; simp
    f0_eq := hf0
    norm_z1 := by
      have hz1 : z 1 = b 0 := by
        ext r
        unfold z linComb
        rw [Fin.sum_univ_succ]
        have h10 : pepX h 1 0 = 1 := rfl
        rw [h10, one_mul]
        have hrest : ∑ x : Fin 5, pepX h 1 x.succ * b x.succ r = 0 := by
          apply Finset.sum_eq_zero; intro x _
          have h0 : pepX h 1 x.succ = 0 := by
            have hnot : ¬ x.val < (0 : Fin 5).val := Nat.not_lt_zero _
            change (if hm : x.val < (0 : Fin 5).val then
              -h ⟨x.val, Nat.lt_of_lt_of_le hm (Nat.le_of_lt_succ (0 : Fin 5).isLt)⟩ else (0 : ℝ)) = 0
            simp only [hnot, ↓reduceDIte]
          rw [h0, zero_mul]
        rw [hrest, add_zero]
      rw [hz1]; unfold normSq; rw [hb_dot 0 0]; exact hP00
    gd_step := by
      intro m
      ext r
      unfold z g linComb
      have hsplit6 : ∀ u : Fin 6 → ℝ,
          ∑ a : Fin 6, u a * b a r = u 0 * b 0 r + ∑ x : Fin 5, u x.succ * b x.succ r :=
        fun u => Fin.sum_univ_succ _
      rw [hsplit6, hsplit6, hsplit6]
      have hx1 : pepX h m.succ.succ 0 = 1 := rfl
      have hx2 : pepX h m.castSucc.succ 0 = 1 := rfl
      have hg0 : pepG (K := ℝ) (N := 4) m.castSucc.succ 0 = 0 := rfl
      simp only [hx1, hx2, hg0, one_mul, zero_mul, zero_add]
      have hdiff :
          (b 0 r + ∑ x : Fin 5, pepX h m.succ.succ x.succ * b x.succ r) =
          (b 0 r + ∑ x : Fin 5, pepX h m.castSucc.succ x.succ * b x.succ r) -
            h m * ∑ x : Fin 5, pepG (K := ℝ) (N := 4) m.castSucc.succ x.succ * b x.succ r := by
        rw [Finset.mul_sum, add_sub_assoc, ← Finset.sum_sub_distrib]
        congr 1
        apply Finset.sum_congr rfl
        intro x _
        show pepX h m.succ.succ x.succ * b x.succ r =
          pepX h m.castSucc.succ x.succ * b x.succ r -
            h m * ((if x = m.castSucc then (1 : ℝ) else 0) * b x.succ r)
        by_cases hxlt : x.val < m.val
        · have hx1' : x.val < m.succ.val := Nat.lt_succ_of_lt hxlt
          have hne : x ≠ m.castSucc := fun he => by subst he; exact Nat.lt_irrefl _ hxlt
          have hA : pepX h m.succ.succ x.succ = -h ⟨x.val, by omega⟩ := by
            show (if hm : x.val < m.succ.val then _ else _) = _; simp only [hx1', ↓reduceDIte]
          have hB' : pepX h m.castSucc.succ x.succ = -h ⟨x.val, by omega⟩ := by
            show (if hm : x.val < m.castSucc.val then _ else _) = _
            have hxlt' : x.val < m.castSucc.val := hxlt
            simp only [hxlt', ↓reduceDIte]
          rw [hA, hB']; simp only [hne, ↓reduceIte]; ring
        · by_cases hxeq : x = m.castSucc
          · subst hxeq
            have hx1' : m.castSucc.val < m.succ.val := Nat.lt_succ_self m.val
            have hx2' : ¬ m.castSucc.val < m.castSucc.val := Nat.lt_irrefl _
            have hA : pepX h m.succ.succ m.castSucc.succ = -h m := by
              show (if hm : m.castSucc.val < m.succ.val then _ else _) = _
              simp only [hx1', ↓reduceDIte]
            have hB' : pepX h m.castSucc.succ m.castSucc.succ = 0 := by
              show (if hm : m.castSucc.val < m.castSucc.val then _ else _) = _
              simp only [hx2', ↓reduceDIte]
            rw [hA, hB']; simp only [↓reduceIte]; ring
          · have hx2' : ¬ x.val < m.castSucc.val := hxlt
            have hx1' : ¬ x.val < m.succ.val := by
              intro hlt
              rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h' | he
              · exact hxlt h'
              · exact hxeq (Fin.ext he)
            have hA : pepX h m.succ.succ x.succ = 0 := by
              show (if hm : x.val < m.succ.val then _ else _) = _; simp only [hx1', ↓reduceDIte]
            have hB' : pepX h m.castSucc.succ x.succ = 0 := by
              show (if hm : x.val < m.castSucc.val then _ else _) = _; simp only [hx2', ↓reduceDIte]
            rw [hA, hB']; simp only [hxeq, ↓reduceIte]; ring
      exact hdiff
    cocoercive := by
      intro i j
      have hdz : (fun r => z i r - z j r) = linComb (fun a => pepX h i a - pepX h j a) b := by
        ext r; unfold z linComb; rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro a _; ring
      have hdg : (fun r => g i r - g j r) = linComb (fun a => pepG i a - pepG j a) b := by
        ext r; unfold g linComb; rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro a _; ring
      have hquad :
          dot (g j) (fun r => z i r - z j r) + (1 / 2 : ℝ) * normSq (fun r => g i r - g j r) =
          (1 / 2 : ℝ) * ∑ a : Fin 6, ∑ c : Fin 6,
            pepTwoM h i j a c * (∑ p : Fin 5, ∑ q : Fin 5, U a p * Q p q * U c q) := by
        rw [hdz, hdg]; dsimp only [g]
        rw [dot_linComb, normSq_linComb]
        have hsym :
            ∑ a : Fin 6, ∑ c : Fin 6,
              (pepG (K := ℝ) (N := 4) j a * (pepX h i c - pepX h j c)) * dot (b a) (b c) =
            ∑ a : Fin 6, ∑ c : Fin 6,
              ((pepX h i a - pepX h j a) * pepG (K := ℝ) (N := 4) j c) * dot (b a) (b c) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro a _
          apply Finset.sum_congr rfl; intro c _
          have hcomm : dot (b c) (b a) = dot (b a) (b c) := by
            unfold dot; apply Finset.sum_congr rfl; intro r _; ring
          rw [hcomm]; ring
        have hadd :
            ∑ a : Fin 6, ∑ c : Fin 6,
              (pepG (K := ℝ) (N := 4) j a * (pepX h i c - pepX h j c)) * dot (b a) (b c) =
            (1 / 2 : ℝ) * ∑ a : Fin 6, ∑ c : Fin 6,
              (pepG (K := ℝ) (N := 4) j a * (pepX h i c - pepX h j c) +
                (pepX h i a - pepX h j a) * pepG (K := ℝ) (N := 4) j c) * dot (b a) (b c) := by
          have h2 :
              ∑ a : Fin 6, ∑ c : Fin 6,
                (pepG (K := ℝ) (N := 4) j a * (pepX h i c - pepX h j c) +
                  (pepX h i a - pepX h j a) * pepG (K := ℝ) (N := 4) j c) * dot (b a) (b c) =
              (∑ a : Fin 6, ∑ c : Fin 6,
                (pepG (K := ℝ) (N := 4) j a * (pepX h i c - pepX h j c)) * dot (b a) (b c)) +
              (∑ a : Fin 6, ∑ c : Fin 6,
                ((pepX h i a - pepX h j a) * pepG (K := ℝ) (N := 4) j c) * dot (b a) (b c)) := by
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl; intro a _
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl; intro c _; ring
          rw [h2, ← hsym]; ring
        rw [hadd, ← mul_add, ← Finset.sum_add_distrib]
        congr 1
        apply Finset.sum_congr rfl; intro a _
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro c _
        rw [hb_dot a c]; unfold pepTwoM; ring
      have hs := hslack i j
      linarith
  }

/-! ## 2. Exact Affine Decomposition of `pepTwoM` in `h` -/

/-- Partial derivative `∂(pepX h i a) / ∂(h m)` (independent of `h`). -/
def dPepX (m : Fin 4) : Fin 6 → Fin 6 → ℝ :=
  Fin.cases (fun _ => 0)
    (fun k : Fin 5 =>
      Fin.cases 0
        (fun r : Fin 5 => if r.val < k.val ∧ r.val = m.val then -1 else 0))

/-- Partial derivative `∂(pepTwoM h i j a c) / ∂(h m)` (exact, independent of `h`). -/
def dPepTwoM (m : Fin 4) (i j a c : Fin 6) : ℝ :=
  let dxa := dPepX m i a - dPepX m j a
  let dxc := dPepX m i c - dPepX m j c
  pepG (K := ℝ) (N := 4) j a * dxc + dxa * pepG (K := ℝ) (N := 4) j c

lemma pepX_affine (h0 δ : Fin 4 → ℝ) (i a : Fin 6) :
    pepX (fun m => h0 m + δ m) i a = pepX h0 i a + ∑ m : Fin 4, δ m * dPepX m i a := by
  cases i using Fin.cases with
  | zero =>
      simp [pepX, dPepX]
  | succ k =>
      cases a using Fin.cases with
      | zero =>
          simp [pepX, dPepX]
      | succ r =>
          simp only [pepX, dPepX, Fin.cases_succ]
          by_cases hrk : r.val < k.val
          · have hr4 : r.val < 4 := by omega
            have hsum : ∑ m : Fin 4, δ m * (if r.val < k.val ∧ r.val = m.val then (-1 : ℝ) else 0) =
                -δ ⟨r.val, hr4⟩ := by
              have hterm : ∀ m : Fin 4,
                  δ m * (if r.val < k.val ∧ r.val = m.val then (-1 : ℝ) else 0) =
                  if m = ⟨r.val, hr4⟩ then -δ m else 0 := by
                intro m
                by_cases hm : m = ⟨r.val, hr4⟩
                · subst hm; simp [hrk]
                · have hne : r.val ≠ m.val := fun he => hm (Fin.ext he.symm)
                  simp [hm, hne]
              simp_rw [hterm]
              simp
            rw [hsum]
            simp only [hrk, ↓reduceDIte]
            ring
          · simp [hrk]

lemma pepTwoM_affine (h0 δ : Fin 4 → ℝ) (i j a c : Fin 6) :
    pepTwoM (fun m => h0 m + δ m) i j a c =
      pepTwoM h0 i j a c + ∑ m : Fin 4, δ m * dPepTwoM m i j a c := by
  unfold pepTwoM dPepTwoM
  rw [pepX_affine h0 δ i a, pepX_affine h0 δ j a, pepX_affine h0 δ i c, pepX_affine h0 δ j c]
  simp only [Fin.sum_univ_four]
  ring

/-- Inner product `⟨A, P⟩` of two `6 × 6` matrices. -/
def frob6 (A P : Fin 6 → Fin 6 → ℝ) : ℝ :=
  ∑ a : Fin 6, ∑ c : Fin 6, A a c * P a c

lemma frob6_pepTwoM_affine (h0 δ : Fin 4 → ℝ) (i j : Fin 6) (P : Fin 6 → Fin 6 → ℝ) :
    frob6 (pepTwoM (fun m => h0 m + δ m) i j) P =
      frob6 (pepTwoM h0 i j) P + ∑ m : Fin 4, δ m * frob6 (dPepTwoM m i j) P := by
  unfold frob6
  have h1 : ∀ a c : Fin 6,
      pepTwoM (fun m => h0 m + δ m) i j a c * P a c =
      pepTwoM h0 i j a c * P a c + ∑ m : Fin 4, δ m * (dPepTwoM m i j a c * P a c) := by
    intro a c
    rw [pepTwoM_affine, add_mul, Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl; intro m _; ring
  simp_rw [h1, Finset.sum_add_distrib]
  congr 1
  have hswap :
      (∑ a : Fin 6, ∑ c : Fin 6, ∑ m : Fin 4, δ m * (dPepTwoM m i j a c * P a c)) =
      ∑ m : Fin 4, ∑ a : Fin 6, ∑ c : Fin 6, δ m * (dPepTwoM m i j a c * P a c) := by
    conv_lhs =>
      arg 2; ext a
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
  rw [hswap]
  apply Finset.sum_congr rfl; intro m _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro a _
  rw [Finset.mul_sum]

lemma sum_abs_bound_4 (s δ hw : Fin 4 → ℝ) (hδ : ∀ m : Fin 4, |δ m| ≤ hw m) :
    -(∑ m : Fin 4, |s m| * hw m) ≤ ∑ m : Fin 4, s m * δ m := by
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_le_sum
  intro m _
  have h1 : -(s m * δ m) ≤ |s m * δ m| := neg_le_abs _
  have h2 : |s m * δ m| ≤ |s m| * hw m := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hδ m) (abs_nonneg _)
  linarith

/-! ## 3. Soundness of Rank-`≤ 5` Fixed-`P` Affine-`f` Box Certificates (`3,592` Boxes) -/

/-- Every verified Rank-`≤ 5` Fixed-`P` Affine-`f` Box Certificate yields a valid
    `DiscreteCocoercive5D` trajectory achieving `f_5 ≥ target` at EVERY `h` in the box
    `∏_{m=0}^3 [hc m - hw m, hc m + hw m]`. -/
theorem rank5_box_cert_sound {d : Nat} (hd : 5 ≤ d)
    (hc hw : Fin 4 → ℝ)
    (Q : Matrix (Fin 5) (Fin 5) ℝ) (hQ : Q.PosSemidef)
    (U : Fin 6 → Fin 5 → ℝ)
    (f0 : Fin 6 → ℝ) (Γ : Fin 6 → Fin 4 → ℝ) (target : ℝ)
    (hf0_zero : f0 0 = 0) (hΓ0_zero : ∀ m, Γ 0 m = 0)
    (hP00 : (∑ p : Fin 5, ∑ q : Fin 5, U 0 p * Q p q * U 0 q) = 1)
    (hobj : target ≤ f0 5 - ∑ m : Fin 4, |Γ 5 m| * hw m)
    (hslack : ∀ i j : Fin 6,
      let P : Fin 6 → Fin 6 → ℝ := fun a c => ∑ p : Fin 5, ∑ q : Fin 5, U a p * Q p q * U c q
      let c0 := f0 i - f0 j - (1 / 2 : ℝ) * frob6 (pepTwoM hc i j) P
      let sl : Fin 4 → ℝ := fun m => Γ i m - Γ j m - (1 / 2 : ℝ) * frob6 (dPepTwoM m i j) P
      (0 : ℝ) ≤ c0 - ∑ m : Fin 4, |sl m| * hw m)
    (h : Fin 4 → ℝ) (hh : ∀ m : Fin 4, |h m - hc m| ≤ hw m) :
    ∃ (z g : Fin 6 → Fin d → ℝ) (fval : Fin 6 → ℝ),
      DiscreteCocoercive5D h z g fval ∧ target ≤ fval 5 := by
  let δ : Fin 4 → ℝ := fun m => h m - hc m
  have hh_eq : h = fun m => hc m + δ m := by ext m; dsimp [δ]; ring
  let P : Fin 6 → Fin 6 → ℝ := fun a c => ∑ p : Fin 5, ∑ q : Fin 5, U a p * Q p q * U c q
  let fval : Fin 6 → ℝ := fun i => f0 i + ∑ m : Fin 4, Γ i m * δ m
  have hf0 : fval 0 = 0 := by
    dsimp [fval]
    rw [hf0_zero, zero_add]
    exact Finset.sum_eq_zero fun m _ => by rw [hΓ0_zero m, zero_mul]
  have hf5 : target ≤ fval 5 := by
    dsimp [fval]
    have hbd := sum_abs_bound_4 (Γ 5) δ hw hh
    linarith
  have hsl : ∀ i j : Fin 6,
      (0 : ℝ) ≤ fval i - fval j - (1 / 2 : ℝ) * frob6 (pepTwoM h i j) P := by
    intro i j
    rw [hh_eq, frob6_pepTwoM_affine hc δ i j P]
    dsimp [fval]
    let c0 := f0 i - f0 j - (1 / 2 : ℝ) * frob6 (pepTwoM hc i j) P
    let sl : Fin 4 → ℝ := fun m => Γ i m - Γ j m - (1 / 2 : ℝ) * frob6 (dPepTwoM m i j) P
    have hident :
        (f0 i + ∑ m : Fin 4, Γ i m * δ m) - (f0 j + ∑ m : Fin 4, Γ j m * δ m) -
          (1 / 2 : ℝ) * (frob6 (pepTwoM hc i j) P + ∑ m : Fin 4, δ m * frob6 (dPepTwoM m i j) P) =
        c0 + ∑ m : Fin 4, sl m * δ m := by
      dsimp [c0, sl]
      simp only [Fin.sum_univ_four]
      ring
    rw [hident]
    have hbd := sum_abs_bound_4 sl δ hw hh
    have hcert := hslack i j
    dsimp only [P, c0, sl] at hcert ⊢
    linarith
  rcases gram_to_discrete_cocoercive hd h Q hQ U fval hf0 hP00 hsl with ⟨z, g, hdisc⟩
  exact ⟨z, g, fval, hdisc, hf5⟩

/-! ## 4. Soundness of Bernstein Two-Endpoint Rank-`≤ 5` Cone Certificates (`884` Cones) -/

/-- Every verified Bernstein Two-Endpoint Rank-`≤ 5` Cone Certificate yields a valid
    `DiscreteCocoercive5D` trajectory achieving STRICTLY `f_5 > Cstar` at EVERY point
    `h = hStar + τ * ρ * (u + η)` with `τ ∈ (0, 1]`, `η jFace = 0`, `|η m| ≤ α`. -/
theorem bernstein_cone_cert_sound {d : Nat} (hd : 5 ≤ d)
    (hStar u : Fin 4 → ℝ) (ρ α Cstar : ℝ) (jFace : Fin 4)
    (Q0 Q1 : Matrix (Fin 5) (Fin 5) ℝ) (hQ0 : Q0.PosSemidef) (hQ1 : Q1.PosSemidef)
    (U : Fin 6 → Fin 5 → ℝ)
    (f0 f1 : Fin 6 → ℝ) (Γ : Fin 6 → Fin 4 → ℝ)
    (hf0_zero : f0 0 = 0) (hf1_zero : f1 0 = 0) (hΓ0_zero : ∀ m, Γ 0 m = 0)
    (hP0_00 : (∑ p : Fin 5, ∑ q : Fin 5, U 0 p * Q0 p q * U 0 q) = 1)
    (hP1_00 : (∑ p : Fin 5, ∑ q : Fin 5, U 0 p * Q1 p q * U 0 q) = 1)
    (hf0_5 : Cstar ≤ f0 5)
    (hf1_5 : Cstar < f1 5 - α * ∑ m : Fin 4, if m = jFace then 0 else |Γ 5 m|)
    (hbern : ∀ i j : Fin 6,
      let P0 : Fin 6 → Fin 6 → ℝ := fun a c => ∑ p : Fin 5, ∑ q : Fin 5, U a p * Q0 p q * U c q
      let P1 : Fin 6 → Fin 6 → ℝ := fun a c => ∑ p : Fin 5, ∑ q : Fin 5, U a p * Q1 p q * U c q
      let M0_P0 := frob6 (pepTwoM hStar i j) P0
      let M0_P1 := frob6 (pepTwoM hStar i j) P1
      let dMu_P0 := ∑ m : Fin 4, u m * frob6 (dPepTwoM m i j) P0
      let dMu_P1 := ∑ m : Fin 4, u m * frob6 (dPepTwoM m i j) P1
      let c0 := f0 i - f0 j - (1 / 2 : ℝ) * M0_P0
      let b10 := (f0 i - f0 j) + (f1 i - f1 j) - (1 / 2 : ℝ) * (M0_P0 + M0_P1 + ρ * dMu_P0)
      let b1s : Fin 4 → ℝ := fun m => Γ i m - Γ j m - (1 / 2 : ℝ) * ρ * frob6 (dPepTwoM m i j) P0
      let b20 := (f1 i - f1 j) - (1 / 2 : ℝ) * (M0_P1 + ρ * dMu_P1)
      let b2s : Fin 4 → ℝ := fun m => Γ i m - Γ j m - (1 / 2 : ℝ) * ρ * frob6 (dPepTwoM m i j) P1
      0 ≤ c0 ∧
      0 ≤ b10 - α * (∑ m : Fin 4, if m = jFace then 0 else |b1s m|) ∧
      0 ≤ b20 - α * (∑ m : Fin 4, if m = jFace then 0 else |b2s m|))
    (τ : ℝ) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    (η : Fin 4 → ℝ) (hη_face : η jFace = 0) (hη_bd : ∀ m : Fin 4, |η m| ≤ α) :
    ∃ (z g : Fin 6 → Fin d → ℝ) (fval : Fin 6 → ℝ),
      DiscreteCocoercive5D (fun m => hStar m + τ * ρ * (u m + η m)) z g fval ∧
      Cstar < fval 5 := by
  let h : Fin 4 → ℝ := fun m => hStar m + τ * ρ * (u m + η m)
  let Qτ : Matrix (Fin 5) (Fin 5) ℝ := (1 - τ) • Q0 + τ • Q1
  have hQτ : Qτ.PosSemidef := by
    have hHerm : Qτ.IsHermitian := by
      ext a c
      simp only [Qτ, Matrix.conjTranspose_apply, Matrix.add_apply, Matrix.smul_apply,
                 star_trivial, smul_eq_mul]
      have h0 : Q0 c a = Q0 a c := by simpa using congr_fun (congr_fun hQ0.1 a) c
      have h1 : Q1 c a = Q1 a c := by simpa using congr_fun (congr_fun hQ1.1 a) c
      rw [h0, h1]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun x => ?_
    have h0 := hQ0.dotProduct_mulVec_nonneg x
    have h1 := hQ1.dotProduct_mulVec_nonneg x
    have hlin : star x ⬝ᵥ (Qτ *ᵥ x) =
        (1 - τ) * (star x ⬝ᵥ (Q0 *ᵥ x)) + τ * (star x ⬝ᵥ (Q1 *ᵥ x)) := by
      simp only [Qτ, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
                 smul_eq_mul]
    rw [hlin]
    exact add_nonneg (mul_nonneg (by linarith) h0) (mul_nonneg (le_of_lt hτ0) h1)
  let P0 : Fin 6 → Fin 6 → ℝ := fun a c => ∑ p : Fin 5, ∑ q : Fin 5, U a p * Q0 p q * U c q
  let P1 : Fin 6 → Fin 6 → ℝ := fun a c => ∑ p : Fin 5, ∑ q : Fin 5, U a p * Q1 p q * U c q
  let Pτ : Fin 6 → Fin 6 → ℝ := fun a c => ∑ p : Fin 5, ∑ q : Fin 5, U a p * Qτ p q * U c q
  have hPτ_eq : ∀ a c : Fin 6, Pτ a c = (1 - τ) * P0 a c + τ * P1 a c := by
    intro a c
    dsimp only [Pτ, P0, P1, Qτ]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro p _
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro q _
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hPτ_00 : (∑ p : Fin 5, ∑ q : Fin 5, U 0 p * Qτ p q * U 0 q) = 1 := by
    change Pτ 0 0 = 1
    rw [hPτ_eq]
    dsimp only [P0, P1]
    rw [hP0_00, hP1_00]; ring
  have hface_bound : ∀ s : Fin 4 → ℝ,
      -(α * ∑ m : Fin 4, if m = jFace then 0 else |s m|) ≤ ∑ m : Fin 4, s m * η m := by
    intro s
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum
    intro m _
    by_cases hm : m = jFace
    · subst hm; simp [hη_face]
    · simp only [hm, ↓reduceIte]
      have h1 : -(s m * η m) ≤ |s m * η m| := neg_le_abs _
      have h2 : |s m * η m| ≤ |s m| * α := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hη_bd m) (abs_nonneg _)
      linarith
  let fval : Fin 6 → ℝ := fun i => (1 - τ) * f0 i + τ * (f1 i + ∑ m : Fin 4, Γ i m * η m)
  have hf0 : fval 0 = 0 := by
    dsimp [fval]; rw [hf0_zero, hf1_zero]
    have h0 : ∑ m : Fin 4, Γ 0 m * η m = 0 :=
      Finset.sum_eq_zero fun m _ => by rw [hΓ0_zero m, zero_mul]
    rw [h0]; ring
  have hf5 : Cstar < fval 5 := by
    dsimp [fval]
    have hbd := hface_bound (Γ 5)
    have h1 : Cstar < f1 5 + ∑ m : Fin 4, Γ 5 m * η m := by linarith
    have h2 : (1 - τ) * Cstar ≤ (1 - τ) * f0 5 :=
      mul_le_mul_of_nonneg_left hf0_5 (by linarith)
    have h3 : τ * Cstar < τ * (f1 5 + ∑ m : Fin 4, Γ 5 m * η m) :=
      mul_lt_mul_of_pos_left h1 hτ0
    linarith
  have hsl : ∀ i j : Fin 6,
      (0 : ℝ) ≤ fval i - fval j - (1 / 2 : ℝ) * frob6 (pepTwoM h i j) Pτ := by
    intro i j
    have hfrob_lin : ∀ A : Fin 6 → Fin 6 → ℝ,
        frob6 A Pτ = (1 - τ) * frob6 A P0 + τ * frob6 A P1 := by
      intro A; unfold frob6
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro a _
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro c _
      rw [hPτ_eq a c]; ring
    have hM_aff := frob6_pepTwoM_affine hStar (fun m => τ * ρ * (u m + η m)) i j Pτ
    change frob6 (pepTwoM h i j) Pτ = _ at hM_aff
    rw [hM_aff, hfrob_lin (pepTwoM hStar i j)]
    have hsum_dM :
        ∑ m : Fin 4, τ * ρ * (u m + η m) * frob6 (dPepTwoM m i j) Pτ =
        (1 - τ) * τ * ρ * (∑ m : Fin 4, u m * frob6 (dPepTwoM m i j) P0) +
        (1 - τ) * τ * ρ * (∑ m : Fin 4, η m * frob6 (dPepTwoM m i j) P0) +
        τ ^ 2 * ρ * (∑ m : Fin 4, u m * frob6 (dPepTwoM m i j) P1) +
        τ ^ 2 * ρ * (∑ m : Fin 4, η m * frob6 (dPepTwoM m i j) P1) := by
      simp_rw [hfrob_lin (dPepTwoM _ i j), Fin.sum_univ_four]
      ring
    rw [hsum_dM]
    rcases hbern i j with ⟨hc0, hb1, hb2⟩
    let b1s : Fin 4 → ℝ := fun m => Γ i m - Γ j m - (1 / 2 : ℝ) * ρ * frob6 (dPepTwoM m i j) P0
    let b2s : Fin 4 → ℝ := fun m => Γ i m - Γ j m - (1 / 2 : ℝ) * ρ * frob6 (dPepTwoM m i j) P1
    have hb1_nn : 0 ≤ ((f0 i - f0 j) + (f1 i - f1 j) -
        (1 / 2 : ℝ) * (frob6 (pepTwoM hStar i j) P0 + frob6 (pepTwoM hStar i j) P1 +
          ρ * ∑ m : Fin 4, u m * frob6 (dPepTwoM m i j) P0)) + ∑ m : Fin 4, b1s m * η m := by
      have hbd := hface_bound b1s
      dsimp only [P0, P1, b1s] at hb1 hbd ⊢
      linarith
    have hb2_nn : 0 ≤ ((f1 i - f1 j) -
        (1 / 2 : ℝ) * (frob6 (pepTwoM hStar i j) P1 +
          ρ * ∑ m : Fin 4, u m * frob6 (dPepTwoM m i j) P1)) + ∑ m : Fin 4, b2s m * η m := by
      have hbd := hface_bound b2s
      dsimp only [P0, P1, b2s] at hb2 hbd ⊢
      linarith
    have hbern_ident :
        fval i - fval j -
          (1 / 2 : ℝ) * (((1 - τ) * frob6 (pepTwoM hStar i j) P0 + τ * frob6 (pepTwoM hStar i j) P1) +
            ((1 - τ) * τ * ρ * (∑ m : Fin 4, u m * frob6 (dPepTwoM m i j) P0) +
             (1 - τ) * τ * ρ * (∑ m : Fin 4, η m * frob6 (dPepTwoM m i j) P0) +
             τ ^ 2 * ρ * (∑ m : Fin 4, u m * frob6 (dPepTwoM m i j) P1) +
             τ ^ 2 * ρ * (∑ m : Fin 4, η m * frob6 (dPepTwoM m i j) P1))) =
        (1 - τ) ^ 2 * (f0 i - f0 j - (1 / 2 : ℝ) * frob6 (pepTwoM hStar i j) P0) +
        τ * (1 - τ) * (((f0 i - f0 j) + (f1 i - f1 j) -
          (1 / 2 : ℝ) * (frob6 (pepTwoM hStar i j) P0 + frob6 (pepTwoM hStar i j) P1 +
            ρ * ∑ m : Fin 4, u m * frob6 (dPepTwoM m i j) P0)) + ∑ m : Fin 4, b1s m * η m) +
        τ ^ 2 * (((f1 i - f1 j) -
          (1 / 2 : ℝ) * (frob6 (pepTwoM hStar i j) P1 +
            ρ * ∑ m : Fin 4, u m * frob6 (dPepTwoM m i j) P1)) + ∑ m : Fin 4, b2s m * η m) := by
      dsimp only [fval, b1s]
      simp only [Fin.sum_univ_four]
      ring
    rw [hbern_ident]
    have hterm0 : 0 ≤ (1 - τ) ^ 2 * (f0 i - f0 j - (1 / 2 : ℝ) * frob6 (pepTwoM hStar i j) P0) :=
      mul_nonneg (sq_nonneg _) hc0
    have hterm1 : 0 ≤ τ * (1 - τ) * (((f0 i - f0 j) + (f1 i - f1 j) -
        (1 / 2 : ℝ) * (frob6 (pepTwoM hStar i j) P0 + frob6 (pepTwoM hStar i j) P1 +
          ρ * ∑ m : Fin 4, u m * frob6 (dPepTwoM m i j) P0)) + ∑ m : Fin 4, b1s m * η m) :=
      mul_nonneg (mul_nonneg (le_of_lt hτ0) (by linarith)) hb1_nn
    have hterm2 : 0 ≤ τ ^ 2 * (((f1 i - f1 j) -
        (1 / 2 : ℝ) * (frob6 (pepTwoM hStar i j) P1 +
          ρ * ∑ m : Fin 4, u m * frob6 (dPepTwoM m i j) P1)) + ∑ m : Fin 4, b2s m * η m) :=
      mul_nonneg (sq_nonneg _) hb2_nn
    linarith
  rcases gram_to_discrete_cocoercive hd h Qτ hQτ U fval hf0 hPτ_00 hsl with ⟨z, g, hdisc⟩
  exact ⟨z, g, fval, hdisc, hf5⟩

/-! ## 5. Geometric 8-Face Collar Coverage Lemma -/

/-- Every nonzero displacement `h ∈ B_∞(h*, ρ) \ {h*}` lies on a positive ray
    `h = h* + τ * ρ * v` (`0 < τ ≤ 1`) passing through one of the `8` faces of `∂[-1, 1]⁴`
    (`v jFace = ±1` and `|v m| ≤ 1` for all `m`). -/
theorem collar_covered_by_8_faces (hStar h : Fin 4 → ℝ) (ρ : ℝ) (hρ : 0 < ρ)
    (hne : h ≠ hStar) (hball : ∀ m : Fin 4, |h m - hStar m| ≤ ρ) :
    ∃ (jFace : Fin 4) (σ τ : ℝ) (v : Fin 4 → ℝ),
      (σ = 1 ∨ σ = -1) ∧ 0 < τ ∧ τ ≤ 1 ∧
      v jFace = σ ∧ (∀ m : Fin 4, |v m| ≤ 1) ∧
      h = fun m => hStar m + τ * ρ * v m := by
  have hne_coord : ∃ m : Fin 4, h m ≠ hStar m := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  have hne_fin : (Finset.univ : Finset (Fin 4)).Nonempty := ⟨0, Finset.mem_univ 0⟩
  rcases Finset.exists_max_image Finset.univ (fun m : Fin 4 => |h m - hStar m|) hne_fin with
    ⟨jFace, _, hjMax⟩
  let M : ℝ := |h jFace - hStar jFace|
  have hM_pos : 0 < M := by
    rcases hne_coord with ⟨m0, hm0⟩
    have hm0_pos : 0 < |h m0 - hStar m0| := abs_pos.mpr (sub_ne_zero.mpr hm0)
    exact lt_of_lt_of_le hm0_pos (hjMax m0 (Finset.mem_univ m0))
  have hM_le : M ≤ ρ := hball jFace
  let τ : ℝ := M / ρ
  have hτ_pos : 0 < τ := div_pos hM_pos hρ
  have hτ_le : τ ≤ 1 := (div_le_one hρ).mpr hM_le
  let v : Fin 4 → ℝ := fun m => (h m - hStar m) / M
  have hv_bd : ∀ m : Fin 4, |v m| ≤ 1 := by
    intro m
    dsimp [v]
    rw [abs_div, abs_of_pos hM_pos]
    exact (div_le_one hM_pos).mpr (hjMax m (Finset.mem_univ m))
  have hv_face : v jFace = 1 ∨ v jFace = -1 := by
    dsimp [v, M]
    rcases le_or_gt 0 (h jFace - hStar jFace) with hge | hlt
    · left
      have hpos : 0 < h jFace - hStar jFace := lt_of_le_of_ne hge (by
        intro hz; dsimp only [M] at hM_pos; rw [← hz, abs_zero] at hM_pos; exact lt_irrefl 0 hM_pos)
      rw [abs_of_pos hpos, div_self (ne_of_gt hpos)]
    · right
      rw [abs_of_neg hlt, div_neg, div_self (ne_of_lt hlt)]
  have hrec : h = fun m => hStar m + τ * ρ * v m := by
    ext m
    dsimp [τ, v]
    have hρ_ne : ρ ≠ 0 := ne_of_gt hρ
    have hM_ne : M ≠ 0 := ne_of_gt hM_pos
    field_simp [hρ_ne, hM_ne]
    ring
  rcases hv_face with hpos | hneg
  · exact ⟨jFace, 1, τ, v, Or.inl rfl, hτ_pos, hτ_le, hpos, hv_bd, hrec⟩
  · exact ⟨jFace, -1, τ, v, Or.inr rfl, hτ_pos, hτ_le, hneg, hv_bd, hrec⟩

/-! ## 6. Lifting 1D Witnesses into Arbitrary Dimension `d ≥ 1` & Master Global Assembly -/

/-- Lift any 1D `1`-smooth convex function `(f1, g1)` into `ℝ^d` (`d ≥ 1`) along coordinate `0`,
    preserving `IsOneSmoothConvex`, `g x_* = 0`, `‖x_0 - x_*‖² = 1`, and the exact 4-step rate! -/
theorem lift_1d_witness_to_d {d : Nat} (hd : 1 ≤ d)
    (f1 : (Fin 1 → ℝ) → ℝ) (g1 : (Fin 1 → ℝ) → (Fin 1 → ℝ))
    (hs1 : IsOneSmoothConvex f1 g1) (h : Fin 4 → ℝ)
    (hg0 : g1 0 = 0) :
    ∃ (f : (Fin d → ℝ) → ℝ) (g : (Fin d → ℝ) → (Fin d → ℝ)) (xStar x0 : Fin d → ℝ),
      IsOneSmoothConvex f g ∧ g xStar = 0 ∧ normSq (fun r => x0 r - xStar r) = 1 ∧
      f (gdIter g x0 h (Fin.last 4)) - f xStar =
        f1 (gdIter g1 (fun _ => 1) h (Fin.last 4)) - f1 0 := by
  let idx0 : Fin d := ⟨0, hd⟩
  let proj : (Fin d → ℝ) → (Fin 1 → ℝ) := fun x _ => x idx0
  let f : (Fin d → ℝ) → ℝ := fun x => f1 (proj x)
  let g : (Fin d → ℝ) → (Fin d → ℝ) := fun x r => if r = idx0 then g1 (proj x) 0 else 0
  let xStar : Fin d → ℝ := 0
  let x0 : Fin d → ℝ := fun r => if r = idx0 then 1 else 0
  have hs : IsOneSmoothConvex f g := by
    intro x y
    have h1 := hs1 (proj x) (proj y)
    have hdot : dot (g y) (fun r => x r - y r) = dot (g1 (proj y)) (fun r => proj x r - proj y r) := by
      unfold dot g proj
      simp only [Fin.sum_univ_one, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hnsq : normSq (fun r => g x r - g y r) =
        normSq (fun r => g1 (proj x) r - g1 (proj y) r) := by
      unfold normSq dot g proj
      have hterm : ∀ r : Fin d,
          ((if r = idx0 then g1 (fun _ => x idx0) 0 else 0) -
            (if r = idx0 then g1 (fun _ => y idx0) 0 else 0)) *
          ((if r = idx0 then g1 (fun _ => x idx0) 0 else 0) -
            (if r = idx0 then g1 (fun _ => y idx0) 0 else 0)) =
          if r = idx0 then (g1 (fun _ => x idx0) 0 - g1 (fun _ => y idx0) 0) *
            (g1 (fun _ => x idx0) 0 - g1 (fun _ => y idx0) 0) else 0 := by
        intro r; split_ifs <;> ring
      simp_rw [hterm]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Fin.sum_univ_one]
    dsimp only [f]
    rw [hdot, hnsq]
    exact h1
  have hgStar : g xStar = 0 := by
    ext r; dsimp [g, proj, xStar]
    have hp : (fun _ : Fin 1 => (0 : ℝ)) = 0 := rfl
    rw [hp, hg0]; simp
  have hnorm : normSq (fun r => x0 r - xStar r) = 1 := by
    unfold normSq dot x0 xStar
    simp only [Pi.zero_apply]
    have hterm : ∀ r : Fin d,
        ((if r = idx0 then (1 : ℝ) else 0) - 0) * ((if r = idx0 then (1 : ℝ) else 0) - 0) =
        if r = idx0 then 1 else 0 := by intro r; split_ifs <;> ring
    simp_rw [hterm]
    simp
  have hproj_iter : ∀ k : Fin 5, proj (gdIter g x0 h k) = gdIter g1 (fun _ => 1) h k := by
    intro k
    induction k using Fin.induction with
    | zero =>
        ext r; change (if idx0 = idx0 then (1 : ℝ) else 0) = 1; simp only [↓reduceIte]
    | succ m ih =>
        ext r
        rw [gdIter_succ, gdIter_succ]
        change gdIter g x0 h m.castSucc idx0 -
          h m * (if idx0 = idx0 then g1 (proj (gdIter g x0 h m.castSucc)) 0 else 0) =
          gdIter g1 (fun _ => 1) h m.castSucc r - h m * g1 (gdIter g1 (fun _ => 1) h m.castSucc) r
        have hprev := congr_fun ih 0
        dsimp only [proj] at hprev
        simp only [↓reduceIte, ih, hprev, Fin.eq_zero r]
  refine ⟨f, g, xStar, x0, hs, hgStar, hnorm, ?_⟩
  dsimp only [f]
  rw [hproj_iter (Fin.last 4)]
  rfl

/-- Explicit statement of Taylor–Hendrickx–Glineur (2017, Theorem 4) specialized to
    6-point `1`-smooth convex interpolation in `ℝ^d` along a 4-step GD trajectory. -/
def Interpolable5D (d : Nat) : Prop :=
  ∀ (h : Fin 4 → ℝ) (z g : Fin 6 → Fin d → ℝ) (fval : Fin 6 → ℝ),
    DiscreteCocoercive5D h z g fval →
    ∃ (f : (Fin d → ℝ) → ℝ) (grad : (Fin d → ℝ) → (Fin d → ℝ)),
      IsOneSmoothConvex f grad ∧ grad (z 0) = 0 ∧
      normSq (fun r => z 1 r - z 0 r) = 1 ∧
      f (gdIter grad (z 1) h (Fin.last 4)) - f (z 0) = fval 5

/-- **Master Assembly Theorem for Theorem A (Exact Global Minimax Optimality & Twin Uniqueness)**:
    For every dimension `d ≥ 5` satisfying `Interpolable5D d` (THG 2017, Theorem 4), given the
    verified finite-cover lower-bound witnesses on `[0, 4096]⁴ \ (B_∞(h_A, 5/64) ∪ B_∞(h_B, 5/64))`
    and the verified Bernstein collar cones on `(B_∞(h_A, 5/64) \ {h_A}) ∪ (B_∞(h_B, 5/64) \ {h_B})`:
    1. Both twins `h_A^{(4)}, h_B^{(4)}` are strictly positive and achieve worst-case rate `≤ C_4^{OBS-F}`.
    2. Every other nonnegative schedule `h ∈ ℝ_+^4 \ {h_A^{(4)}, h_B^{(4)}}` admits a `1`-smooth convex
       function `(f, g)` on `ℝ^d` with `g(x_*) = 0`, `‖x_0 - x_*‖² = 1`, and STRICT inequality
       `f(x_4) - f(x_*) > C_4^{OBS-F}`! -/
theorem theorem_a_global_optimality_assembly (d : Nat) (hd : 5 ≤ d)
    (hInterp : Interpolable5D d)
    (θ₄ : ℝ) (hroot : θ₄ ^ 8 + 22 * θ₄ ^ 4 - 7 = 0)
    (hlo : (74839619 / 100000000 : ℝ) ≤ θ₄) (hhi : θ₄ ≤ (74839620 / 100000000 : ℝ))
    (hBulkCover : ∀ h : Fin 4 → ℝ,
      (∀ m, 0 ≤ h m ∧ h m ≤ 4096) →
      (∃ m, (5 / 64 : ℝ) < |h m - hA4Real θ₄ m|) →
      (∃ m, (5 / 64 : ℝ) < |h m - hB4Real θ₄ m|) →
      (∃ (f1 : (Fin 1 → ℝ) → ℝ) (g1 : (Fin 1 → ℝ) → (Fin 1 → ℝ)),
        IsOneSmoothConvex f1 g1 ∧ g1 0 = 0 ∧
        (155851 / 5000000 : ℝ) ≤ f1 (gdIter g1 (fun _ => 1) h (Fin.last 4)) - f1 0) ∨
      (∃ (z g : Fin 6 → Fin d → ℝ) (fval : Fin 6 → ℝ),
        DiscreteCocoercive5D h z g fval ∧ (155851 / 5000000 : ℝ) ≤ fval 5))
    (hCollarA : ∀ h : Fin 4 → ℝ, h ≠ hA4Real θ₄ →
      (∀ m, |h m - hA4Real θ₄ m| ≤ (5 / 64 : ℝ)) →
      ∃ (z g : Fin 6 → Fin d → ℝ) (fval : Fin 6 → ℝ),
        DiscreteCocoercive5D h z g fval ∧ C4Real θ₄ < fval 5)
    (hCollarB : ∀ h : Fin 4 → ℝ, h ≠ hB4Real θ₄ →
      (∀ m, |h m - hB4Real θ₄ m| ≤ (5 / 64 : ℝ)) →
      ∃ (z g : Fin 6 → Fin d → ℝ) (fval : Fin 6 → ℝ),
        DiscreteCocoercive5D h z g fval ∧ C4Real θ₄ < fval 5) :
    -- (1) Exact upper bound at both twins
    (∀ (f : (Fin d → ℝ) → ℝ) (g : (Fin d → ℝ) → (Fin d → ℝ)),
      IsOneSmoothConvex f g → ∀ xStar x0 : Fin d → ℝ, g xStar = 0 →
      f (gdIter g x0 (hA4Real θ₄) (Fin.last 4)) - f xStar ≤
        C4Real θ₄ * normSq (fun r => x0 r - xStar r) ∧
      f (gdIter g x0 (hB4Real θ₄) (Fin.last 4)) - f xStar ≤
        C4Real θ₄ * normSq (fun r => x0 r - xStar r)) ∧
    -- (2) Strict suboptimality of every other nonnegative schedule h ∈ ℝ_+^4
    (∀ h : Fin 4 → ℝ, (∀ m, 0 ≤ h m) → h ≠ hA4Real θ₄ → h ≠ hB4Real θ₄ →
      ∃ (f : (Fin d → ℝ) → ℝ) (g : (Fin d → ℝ) → (Fin d → ℝ)) (xStar x0 : Fin d → ℝ),
        IsOneSmoothConvex f g ∧ g xStar = 0 ∧ normSq (fun r => x0 r - xStar r) = 1 ∧
        C4Real θ₄ < f (gdIter g x0 h (Fin.last 4)) - f xStar) := by
  have hC4_lt : C4Real θ₄ < (155851 / 5000000 : ℝ) := C4_lt_qStar θ₄ hlo hhi
  have hC4_lt_tenth : C4Real θ₄ < (1 / 10 : ℝ) := by linarith
  constructor
  · intro f g hs xStar x0 hgs
    exact obsf_n4_twin_upper_bounds d f g hs xStar x0 hgs θ₄ hroot hlo hhi
  · intro h hnn hneA hneB
    by_cases hbox : ∀ m : Fin 4, h m ≤ 4096
    · by_cases hinA : ∀ m : Fin 4, |h m - hA4Real θ₄ m| ≤ (5 / 64 : ℝ)
      · rcases hCollarA h hneA hinA with ⟨z, g, fval, hdisc, hgt⟩
        rcases hInterp h z g fval hdisc with ⟨f, grad, hs, hgs, hnorm, heq⟩
        exact ⟨f, grad, z 0, z 1, hs, hgs, hnorm, by linarith⟩
      · by_cases hinB : ∀ m : Fin 4, |h m - hB4Real θ₄ m| ≤ (5 / 64 : ℝ)
        · rcases hCollarB h hneB hinB with ⟨z, g, fval, hdisc, hgt⟩
          rcases hInterp h z g fval hdisc with ⟨f, grad, hs, hgs, hnorm, heq⟩
          exact ⟨f, grad, z 0, z 1, hs, hgs, hnorm, by linarith⟩
        · have houtA : ∃ m, (5 / 64 : ℝ) < |h m - hA4Real θ₄ m| := by
            push Not at hinA; exact hinA
          have houtB : ∃ m, (5 / 64 : ℝ) < |h m - hB4Real θ₄ m| := by
            push Not at hinB; exact hinB
          rcases hBulkCover h (fun m => ⟨hnn m, hbox m⟩) houtA houtB with h1D | h5D
          · rcases h1D with ⟨f1, g1, hs1, hg0, hrate⟩
            rcases lift_1d_witness_to_d (by omega : 1 ≤ d) f1 g1 hs1 h hg0 with
              ⟨f, g, xStar, x0, hs, hgs, hnorm, heq⟩
            exact ⟨f, g, xStar, x0, hs, hgs, hnorm, by linarith⟩
          · rcases h5D with ⟨z, g, fval, hdisc, hrate⟩
            rcases hInterp h z g fval hdisc with ⟨f, grad, hs, hgs, hnorm, heq⟩
            exact ⟨f, grad, z 0, z 1, hs, hgs, hnorm, by linarith⟩
    · push Not at hbox
      rcases hbox with ⟨m0, hm0⟩
      rcases exterior_4096_excluded h m0 (le_of_lt hm0) with ⟨μ, _, hs1, hrate⟩
      have hg0 : quadG μ 0 = 0 := by ext r; simp [quadG]
      rcases lift_1d_witness_to_d (by omega : 1 ≤ d) (quadF μ) (quadG μ) hs1 h hg0 with
        ⟨f, g, xStar, x0, hs, hgs, hnorm, heq⟩
      exact ⟨f, g, xStar, x0, hs, hgs, hnorm, by linarith⟩

end ObsfN4Global
