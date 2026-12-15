import Mathlib
import Solution.Interfaces

open Set Metric
open scoped Topology

namespace Hadwiger3D

namespace John

noncomputable section

/-! ### Basic properties of `unitCube`, `halvedDiff`, and affine images -/

lemma unitCube_eq_pi :
    unitCube = (WithLp.equiv 2 (Fin 3 → ℝ)) ⁻¹' Set.pi Set.univ (fun _ => Set.Icc (-1 : ℝ) 1) := by
  ext x
  simp only [unitCube, mem_ofPred_eq, mem_preimage, mem_univ_pi, mem_Icc, abs_le]
  rfl

lemma isCompact_unitCube : IsCompact unitCube := by
  rw [unitCube_eq_pi]
  have hpi : IsCompact (Set.pi Set.univ (fun _ : Fin 3 => Set.Icc (-1 : ℝ) 1)) :=
    isCompact_univ_pi (fun _ => isCompact_Icc)
  exact (EuclideanSpace.equiv (Fin 3) ℝ).toHomeomorph.isCompact_preimage.mpr hpi

lemma convex_unitCube : Convex ℝ unitCube := by
  intro x hx y hy a b ha hb hab i
  have hx' : |x i| ≤ 1 := hx i
  have hy' : |y i| ≤ 1 := hy i
  have h1 : |(a • x + b • y) i| ≤ a * |x i| + b * |y i| := by
    calc |(a • x + b • y) i|
        = |a * x i + b * y i| := rfl
      _ ≤ |a * x i| + |b * y i| := abs_add_le _ _
      _ = a * |x i| + b * |y i| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  calc |(a • x + b • y) i|
      ≤ a * |x i| + b * |y i| := h1
    _ ≤ a * 1 + b * 1 := by gcongr
    _ = 1 := by linarith

lemma closedBall_subset_unitCube : Metric.closedBall (0 : R3) 1 ⊆ unitCube := by
  intro x hx i
  rw [Metric.mem_closedBall, dist_zero_right] at hx
  exact (PiLp.norm_apply_le x i).trans hx

lemma halvedDiff_symm (K : Set R3) (z : R3) : z ∈ halvedDiff K ↔ -z ∈ halvedDiff K := by
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    refine ⟨y, hy, x, hx, ?_⟩
    rw [← smul_neg, neg_sub]
  · rintro ⟨x, hx, y, hy, hz⟩
    refine ⟨y, hy, x, hx, ?_⟩
    have h : z = -(-z) := (neg_neg z).symm
    rw [h, hz, ← smul_neg, neg_sub]

lemma halvedDiff_unitCube : halvedDiff unitCube = unitCube := by
  ext z
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩ i
    have hxi : |x i| ≤ 1 := hx i
    have hyi : |y i| ≤ 1 := hy i
    change |(1 / 2 : ℝ) * (x i - y i)| ≤ 1
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have hsub : |x i - y i| ≤ |x i| + |y i| := abs_sub _ _
    linarith
  · intro hz
    refine ⟨z, hz, -z, ?_, ?_⟩
    · intro i
      simpa using hz i
    · ext i
      change z i = (1 / 2 : ℝ) * (z i - -z i)
      ring

lemma halvedDiff_image_affine (K : Set R3) (A : R3 ≃L[ℝ] R3) (b : R3) :
    halvedDiff ((fun x => A x + b) '' K) = A '' halvedDiff K := by
  ext z
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    refine ⟨(1 / 2 : ℝ) • (x - y), ⟨x, hx, y, hy, rfl⟩, ?_⟩
    rw [map_smul, map_sub]
    congr 1
    rw [add_sub_add_right_eq_sub]
  · rintro ⟨w, ⟨x, hx, y, hy, rfl⟩, rfl⟩
    refine ⟨A x + b, ⟨x, hx, rfl⟩, A y + b, ⟨y, hy, rfl⟩, ?_⟩
    rw [map_smul, map_sub]
    congr 1
    rw [add_sub_add_right_eq_sub]

lemma halvedDiff_image_linearEquiv (K : Set R3) (A : R3 ≃L[ℝ] R3) :
    halvedDiff (A '' K) = A '' halvedDiff K := by
  simpa using halvedDiff_image_affine K A 0

lemma halvedDiff_translate (K : Set R3) (p₀ : R3) :
    halvedDiff ((fun x => x - p₀) '' K) = halvedDiff K := by
  have h := halvedDiff_image_affine K (ContinuousLinearEquiv.refl ℝ R3) (-p₀)
  simpa [sub_eq_add_neg] using h

lemma isConvexBody_image_affine {K : Set R3} (hK : IsConvexBody K)
    (A : R3 ≃L[ℝ] R3) (b : R3) :
    IsConvexBody ((fun x => A x + b) '' K) := by
  rcases hK with ⟨hcomp, hconv, hint⟩
  let e : R3 ≃ₜ R3 := A.toHomeomorph.trans (Homeomorph.addRight b)
  have he : (fun x => A x + b) = e := rfl
  refine ⟨?_, ?_, ?_⟩
  · exact hcomp.image e.continuous
  · intro x hx y hy c d hc hd hcd
    rcases hx with ⟨x', hx', rfl⟩
    rcases hy with ⟨y', hy', rfl⟩
    refine ⟨c • x' + d • y', hconv hx' hy' hc hd hcd, ?_⟩
    dsimp only
    rw [map_add, map_smul, map_smul, smul_add, smul_add]
    have hb : c • b + d • b = b := by rw [← add_smul, hcd, one_smul]
    calc c • A x' + d • A y' + b
        = c • A x' + d • A y' + (c • b + d • b) := by rw [hb]
      _ = c • A x' + c • b + (d • A y' + d • b) := by abel
  · rw [he, ← e.image_interior]
    exact hint.image e

lemma isConvexBody_image_linearEquiv {K : Set R3} (hK : IsConvexBody K)
    (A : R3 ≃L[ℝ] R3) :
    IsConvexBody (A '' K) := by
  simpa using isConvexBody_image_affine hK A 0

lemma zero_mem_interior_halvedDiff {K : Set R3} (hK : IsConvexBody K) :
    (0 : R3) ∈ interior (halvedDiff K) := by
  rcases hK.2.2 with ⟨p, hp⟩
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hp
  rcases hp with ⟨r, hr, hball⟩
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  refine ⟨r, hr, fun z hz => ?_⟩
  rw [Metric.mem_ball, dist_zero_right] at hz
  have hpz1 : p + z ∈ K := hball (by simpa [Metric.mem_ball, dist_eq_norm] using hz)
  have hpz2 : p - z ∈ K := hball (by simpa [Metric.mem_ball, dist_eq_norm, norm_neg] using hz)
  refine ⟨p + z, hpz1, p - z, hpz2, ?_⟩
  ext i
  change z i = (1 / 2 : ℝ) * (p i + z i - (p i - z i))
  ring

lemma halvedDiff_isConvexBody {K : Set R3} (hK : IsConvexBody K) :
    IsConvexBody (halvedDiff K) := by
  refine ⟨?_, ?_, ⟨0, zero_mem_interior_halvedDiff hK⟩⟩
  · have hEq : halvedDiff K = (fun p : R3 × R3 => (1 / 2 : ℝ) • (p.1 - p.2)) '' (K ×ˢ K) := by
      ext z
      constructor
      · rintro ⟨x, hx, y, hy, rfl⟩
        exact ⟨(x, y), ⟨hx, hy⟩, rfl⟩
      · rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
        exact ⟨x, hx, y, hy, rfl⟩
    rw [hEq]
    exact (hK.1.prod hK.1).image
      (((continuous_const : Continuous fun _ : R3 × R3 => (1 / 2 : ℝ))).smul
        (continuous_fst.sub continuous_snd))
  · intro z₁ hz₁ z₂ hz₂ a b ha hb hab
    rcases hz₁ with ⟨x₁, hx₁, y₁, hy₁, rfl⟩
    rcases hz₂ with ⟨x₂, hx₂, y₂, hy₂, rfl⟩
    refine ⟨a • x₁ + b • x₂, hK.2.1 hx₁ hx₂ ha hb hab,
            a • y₁ + b • y₂, hK.2.1 hy₁ hy₂ ha hb hab, ?_⟩
    ext i
    change a * ((1 / 2 : ℝ) * (x₁ i - y₁ i)) + b * ((1 / 2 : ℝ) * (x₂ i - y₂ i)) =
      (1 / 2 : ℝ) * (a * x₁ i + b * x₂ i - (a * y₁ i + b * y₂ i))
    ring

lemma isParallelepiped_image_affine_iff (K : Set R3) (A : R3 ≃L[ℝ] R3) (b : R3) :
    IsParallelepiped ((fun x => A x + b) '' K) ↔ IsParallelepiped K := by
  constructor
  · rintro ⟨B, c, h⟩
    refine ⟨B.trans A.symm, A.symm (c - b), ?_⟩
    ext x
    constructor
    · intro hx
      have hAx : A x + b ∈ (fun y => B y + c) '' unitCube := by
        rw [← h]
        exact ⟨x, hx, rfl⟩
      rcases hAx with ⟨u, hu, huEq⟩
      refine ⟨u, hu, ?_⟩
      change A.symm (B u) + A.symm (c - b) = x
      rw [← map_add]
      have h1 : B u + (c - b) = A x := by
        have : B u + c = A x + b := huEq
        calc B u + (c - b) = (B u + c) - b := by abel
          _ = (A x + b) - b := by rw [this]
          _ = A x := by abel
      rw [h1, A.symm_apply_apply]
    · rintro ⟨u, hu, rfl⟩
      have hmem : B u + c ∈ (fun y => A y + b) '' K := by
        rw [h]
        exact ⟨u, hu, rfl⟩
      rcases hmem with ⟨y, hy, hyEq⟩
      have hxy : y = A.symm (B u) + A.symm (c - b) := by
        have h1 : A y = B u + (c - b) := by
          have : A y + b = B u + c := hyEq
          calc A y = (A y + b) - b := by abel
            _ = (B u + c) - b := by rw [this]
            _ = B u + (c - b) := by abel
        calc y = A.symm (A y) := (A.symm_apply_apply y).symm
          _ = A.symm (B u + (c - b)) := by rw [h1]
          _ = A.symm (B u) + A.symm (c - b) := map_add _ _ _
      change A.symm (B u) + A.symm (c - b) ∈ K
      rwa [← hxy]
  · rintro ⟨B, c, rfl⟩
    refine ⟨B.trans A, A c + b, ?_⟩
    ext x
    simp only [mem_image, ContinuousLinearEquiv.trans_apply]
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      exact ⟨u, hu, by rw [map_add]; abel⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨B u + c, ⟨u, hu, rfl⟩, by rw [map_add]; abel⟩

lemma isParallelepiped_image_linearEquiv_iff (K : Set R3) (A : R3 ≃L[ℝ] R3) :
    IsParallelepiped (A '' K) ↔ IsParallelepiped K := by
  simpa using isParallelepiped_image_affine_iff K A 0

/-! ### Lemma 5.1: Parallelepipeds and the halved difference body -/

private lemma unitCube_subset_of_signs_mem {K₀ : Set R3} (hconv : Convex ℝ K₀)
    (hsigns : ∀ σ : R3, (∀ i : Fin 3, σ i = 1 ∨ σ i = -1) → σ ∈ K₀) :
    unitCube ⊆ K₀ := by
  let mk : ℝ → ℝ → ℝ → R3 := fun a b c => WithLp.toLp 2 ![a, b, c]
  have hmk_signs : ∀ a b c : ℝ, (a = 1 ∨ a = -1) → (b = 1 ∨ b = -1) → (c = 1 ∨ c = -1) →
      mk a b c ∈ K₀ := by
    intro a b c ha hb hc
    apply hsigns
    intro i
    fin_cases i <;> assumption
  have hcombo : ∀ {u v : R3}, u ∈ K₀ → v ∈ K₀ → ∀ t : ℝ, |t| ≤ 1 →
      ((1 + t) / 2) • u + ((1 - t) / 2) • v ∈ K₀ := by
    intro u v hu hv t ht
    rw [abs_le] at ht
    exact hconv hu hv (by linarith) (by linarith) (by ring)
  have step1 : ∀ a b t : ℝ, (a = 1 ∨ a = -1) → (b = 1 ∨ b = -1) → |t| ≤ 1 →
      mk a b t ∈ K₀ := by
    intro a b t ha hb ht
    have h1 := hcombo (hmk_signs a b 1 ha hb (Or.inl rfl))
      (hmk_signs a b (-1) ha hb (Or.inr rfl)) t ht
    convert h1 using 1
    ext i
    fin_cases i <;> simp [mk] <;> ring
  have step2 : ∀ a t₁ t₂ : ℝ, (a = 1 ∨ a = -1) → |t₁| ≤ 1 → |t₂| ≤ 1 →
      mk a t₁ t₂ ∈ K₀ := by
    intro a t₁ t₂ ha ht₁ ht₂
    have h1 := hcombo (step1 a 1 t₂ ha (Or.inl rfl) ht₂)
      (step1 a (-1) t₂ ha (Or.inr rfl) ht₂) t₁ ht₁
    convert h1 using 1
    ext i
    fin_cases i <;> simp [mk] <;> ring
  intro x hx
  have h1 := hcombo (step2 1 (x 1) (x 2) (Or.inl rfl) (hx 1) (hx 2))
    (step2 (-1) (x 1) (x 2) (Or.inr rfl) (hx 1) (hx 2)) (x 0) (hx 0)
  convert h1 using 1
  ext i
  fin_cases i <;> simp [mk] <;> ring

/-- **Lemma 5.1**: For a convex body `K ⊂ ℝ³`, `halvedDiff K` is a parallelepiped if and only if
`K` is a parallelepiped. -/
theorem _root_.Hadwiger3D.halvedDiff_isParallelepiped_iff {K : Set R3} (hK : IsConvexBody K) :
    IsParallelepiped (halvedDiff K) ↔ IsParallelepiped K := by
  constructor
  · rintro ⟨A, c₀, hS⟩
    -- Step 1: Symmetry of `halvedDiff K` forces `c₀ = 0`.
    have hc₀ : c₀ = 0 := by
      let u : R3 := A.symm c₀
      let y : R3 := WithLp.toLp 2 (fun i => if 0 ≤ u i then (1 : ℝ) else -1)
      have hy : y ∈ unitCube := by
        intro i
        change |if 0 ≤ u i then (1 : ℝ) else -1| ≤ 1
        split_ifs <;> norm_num
      have hmem : A y + c₀ ∈ halvedDiff K := by
        rw [hS]
        exact ⟨y, hy, rfl⟩
      have hneg : -(A y + c₀) ∈ halvedDiff K := (halvedDiff_symm K _).mp hmem
      rw [hS] at hneg
      rcases hneg with ⟨y', hy', hy'Eq⟩
      have hy'_eq : y' = -y - (2 : ℝ) • u := by
        have h1 : A y' = A (-y - (2 : ℝ) • u) := by
          rw [map_sub, map_neg, map_smul, show A u = c₀ from A.apply_symm_apply c₀]
          have : A y' + c₀ = -(A y + c₀) := hy'Eq
          ext i
          have hi := congr_arg (fun v : R3 => v i) this
          change A y' i + c₀ i = -(A y i + c₀ i) at hi
          change A y' i = -A y i - 2 * c₀ i
          linarith
        exact A.injective h1
      have hu0 : u = 0 := by
        ext i
        change u i = 0
        have hi : |y' i| ≤ 1 := hy' i
        rw [hy'_eq] at hi
        change |-y i - 2 * u i| ≤ 1 at hi
        have hyi : y i = if 0 ≤ u i then (1 : ℝ) else -1 := rfl
        rw [hyi] at hi
        split_ifs at hi with hge
        · rw [abs_le] at hi
          linarith
        · push Not at hge
          rw [abs_le] at hi
          linarith
      calc c₀ = A u := (A.apply_symm_apply c₀).symm
        _ = A 0 := by rw [hu0]
        _ = 0 := map_zero A
    -- Step 2: Set `Khat := A.symm '' K`, so `halvedDiff Khat = unitCube`.
    have hS0 : halvedDiff K = A '' unitCube := by
      simpa [hc₀] using hS
    let Khat : Set R3 := A.symm '' K
    have hKhat : IsConvexBody Khat := isConvexBody_image_linearEquiv hK A.symm
    have hKhat_ne : Khat.Nonempty := hKhat.2.2.mono interior_subset
    have hKhat_hd : halvedDiff Khat = unitCube := by
      rw [halvedDiff_image_linearEquiv, hS0, ← Set.image_comp]
      have hcomp : (⇑A.symm ∘ ⇑A) = id := funext A.symm_apply_apply
      rw [hcomp, Set.image_id]
    -- Step 3: For each coordinate `j`, find `min` `a j` and `max` `b j` on `Khat` and prove `b j - a j = 2`.
    have hex_min : ∀ j : Fin 3, ∃ p ∈ Khat, ∀ x ∈ Khat, p j ≤ x j := fun j =>
      hKhat.1.exists_isMinOn hKhat_ne (EuclideanSpace.proj j).continuous.continuousOn
    have hex_max : ∀ j : Fin 3, ∃ q ∈ Khat, ∀ x ∈ Khat, x j ≤ q j := fun j =>
      hKhat.1.exists_isMaxOn hKhat_ne (EuclideanSpace.proj j).continuous.continuousOn
    choose p hp_mem hp_min using hex_min
    choose q hq_mem hq_max using hex_max
    let a : Fin 3 → ℝ := fun j => p j j
    let b : Fin 3 → ℝ := fun j => q j j
    have hba : ∀ j : Fin 3, b j - a j = 2 := by
      intro j
      have hle : b j - a j ≤ 2 := by
        have hmem : (1 / 2 : ℝ) • (q j - p j) ∈ unitCube := by
          rw [← hKhat_hd]
          exact ⟨q j, hq_mem j, p j, hp_mem j, rfl⟩
        have hj := hmem j
        change |(1 / 2 : ℝ) * (q j j - p j j)| ≤ 1 at hj
        rw [abs_le] at hj
        dsimp [a, b]
        linarith
      have hge : 2 ≤ b j - a j := by
        let ej : R3 := WithLp.toLp 2 (Pi.single j (1 : ℝ))
        have hej : ej ∈ unitCube := by
          intro i
          change |(Pi.single j (1 : ℝ) : Fin 3 → ℝ) i| ≤ 1
          by_cases hij : i = j
          · subst hij; simp
          · simp [Pi.single_eq_of_ne hij]
        rw [← hKhat_hd] at hej
        rcases hej with ⟨x, hx, y, hy, hxy⟩
        have hj := congr_arg (fun v : R3 => v j) hxy
        change (Pi.single j (1 : ℝ) : Fin 3 → ℝ) j = (1 / 2 : ℝ) * (x j - y j) at hj
        simp only [Pi.single_eq_same] at hj
        have hxb : x j ≤ b j := hq_max j x hx
        have hay : a j ≤ y j := hp_min j y hy
        linarith
      linarith
    -- Step 4: Translate `Khat` by `t₀ = ((a + b) / 2)` to get `K₀ ⊆ unitCube` containing all `±1` vertices.
    let t₀ : R3 := WithLp.toLp 2 (fun j => (a j + b j) / 2)
    let K₀ : Set R3 := (fun x => x - t₀) '' Khat
    have hK₀_conv : Convex ℝ K₀ := by
      have h := (isConvexBody_image_affine hKhat (ContinuousLinearEquiv.refl ℝ R3) (-t₀)).2.1
      simpa [K₀, sub_eq_add_neg] using h
    have hK₀_sub : K₀ ⊆ unitCube := by
      rintro _ ⟨x, hx, rfl⟩ j
      have hlo : a j ≤ x j := hp_min j x hx
      have hhi : x j ≤ b j := hq_max j x hx
      have hdiff : b j - a j = 2 := hba j
      change |x j - (a j + b j) / 2| ≤ 1
      rw [abs_le]
      constructor <;> linarith
    have hK₀_hd : halvedDiff K₀ = unitCube := by
      rw [halvedDiff_translate, hKhat_hd]
    have hK₀_signs : ∀ σ : R3, (∀ i : Fin 3, σ i = 1 ∨ σ i = -1) → σ ∈ K₀ := by
      intro σ hσ
      have hσ_cube : σ ∈ unitCube := by
        intro i
        rcases hσ i with h | h <;> simp [h]
      rw [← hK₀_hd] at hσ_cube
      rcases hσ_cube with ⟨x, hx, y, hy, hxy⟩
      have hx_eq : x = σ := by
        ext i
        have hi := congr_arg (fun v : R3 => v i) hxy
        change σ i = (1 / 2 : ℝ) * (x i - y i) at hi
        have hxi := abs_le.mp (hK₀_sub hx i)
        have hyi := abs_le.mp (hK₀_sub hy i)
        rcases hσ i with h | h <;> linarith
      rwa [← hx_eq]
    have hK₀_eq : K₀ = unitCube :=
      Subset.antisymm hK₀_sub (unitCube_subset_of_signs_mem hK₀_conv hK₀_signs)
    -- Step 5: Recover `K = A (unitCube + t₀)`.
    refine ⟨A, A t₀, ?_⟩
    ext x
    constructor
    · intro hx
      have hx' : A.symm x - t₀ ∈ unitCube := by
        rw [← hK₀_eq]
        exact ⟨A.symm x, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨A.symm x - t₀, hx', ?_⟩
      dsimp only
      rw [map_sub, A.apply_symm_apply]
      abel
    · rintro ⟨u, hu, rfl⟩
      rw [← hK₀_eq] at hu
      rcases hu with ⟨y, ⟨z, hz, rfl⟩, hyu⟩
      have hzu : z = A u + A t₀ := by
        have hyu' : A.symm z - t₀ = u := hyu
        have h1 : A.symm z = u + t₀ := by
          calc A.symm z = (A.symm z - t₀) + t₀ := by abel
            _ = u + t₀ := by rw [hyu']
        calc z = A (A.symm z) := (A.apply_symm_apply z).symm
          _ = A (u + t₀) := by rw [h1]
          _ = A u + A t₀ := map_add _ _ _
      dsimp only
      rwa [← hzu]
  · rintro ⟨A, b, rfl⟩
    refine ⟨A, 0, ?_⟩
    rw [halvedDiff_image_affine, halvedDiff_unitCube]
    simp

/-! ### Support function properties for compact convex sets -/

lemma supportFn_bddAbove {C : Set R3} (hC : IsCompact C) (u : R3) :
    BddAbove ((fun x : R3 => inner ℝ x u) '' C) := by
  have hcomp : IsCompact ((fun x : R3 => inner ℝ x u) '' C) :=
    hC.image (continuous_id.inner continuous_const)
  exact hcomp.bddAbove

lemma inner_le_supportFn {C : Set R3} (hC : IsCompact C) {x : R3} (hx : x ∈ C) (u : R3) :
    inner ℝ x u ≤ supportFn C u :=
  le_csSup (supportFn_bddAbove hC u) ⟨x, hx, rfl⟩

lemma supportFn_le_iff {C : Set R3} (hC : IsCompact C) (hCne : C.Nonempty) (u : R3) (M : ℝ) :
    supportFn C u ≤ M ↔ ∀ x ∈ C, inner ℝ x u ≤ M := by
  unfold supportFn
  rw [csSup_le_iff (supportFn_bddAbove hC u) (hCne.image _)]
  simp

lemma supportFn_continuous {C : Set R3} (hC : IsCompact C) (hCne : C.Nonempty) :
    Continuous (supportFn C) := by
  rcases hC.isBounded.subset_closedBall (0 : R3) with ⟨R, hR⟩
  have hR_nonneg : 0 ≤ R := by
    rcases hCne with ⟨x₀, hx₀⟩
    have h0 := hR hx₀
    rw [Metric.mem_closedBall, dist_zero_right] at h0
    exact (norm_nonneg x₀).trans h0
  refine Metric.continuous_iff.mpr fun u ε hε => ?_
  refine ⟨ε / (R + 1), div_pos hε (by linarith), fun w hw => ?_⟩
  have hstep : ∀ a b : R3, supportFn C a - supportFn C b ≤ R * ‖a - b‖ := by
    intro a b
    have hle : supportFn C a ≤ supportFn C b + R * ‖a - b‖ := by
      rw [supportFn_le_iff hC hCne]
      intro x hx
      have hxR : ‖x‖ ≤ R := by
        have := hR hx
        rwa [Metric.mem_closedBall, dist_zero_right] at this
      have hcs : inner ℝ x (a - b) ≤ R * ‖a - b‖ := by
        calc inner ℝ x (a - b)
            ≤ |inner ℝ x (a - b)| := le_abs_self _
          _ ≤ ‖x‖ * ‖a - b‖ := abs_real_inner_le_norm x (a - b)
          _ ≤ R * ‖a - b‖ := by gcongr
      have hxb : inner ℝ x b ≤ supportFn C b := inner_le_supportFn hC hx b
      have hsplit : inner ℝ x a = inner ℝ x b + inner ℝ x (a - b) := by
        rw [inner_sub_right]
        ring
      linarith
    linarith
  rw [Real.dist_eq]
  have h1 := hstep w u
  have h2 := hstep u w
  rw [norm_sub_rev] at h2
  have hdist : ‖w - u‖ < ε / (R + 1) := by simpa [dist_eq_norm] using hw
  have hbound : R * ‖w - u‖ < ε := by
    calc R * ‖w - u‖ ≤ R * (ε / (R + 1)) := by gcongr
      _ < (R + 1) * (ε / (R + 1)) := by
          have : 0 < ε / (R + 1) := div_pos hε (by linarith)
          linarith
      _ = ε := mul_div_cancel₀ ε (by linarith)
  rw [abs_lt]
  constructor <;> linarith

lemma supportFn_smul_nonneg {C : Set R3} (hC : IsCompact C) (hCne : C.Nonempty)
    {t : ℝ} (ht : 0 ≤ t) (u : R3) :
    supportFn C (t • u) = t * supportFn C u := by
  apply le_antisymm
  · rw [supportFn_le_iff hC hCne]
    intro x hx
    rw [inner_smul_right]
    exact mul_le_mul_of_nonneg_left (inner_le_supportFn hC hx u) ht
  · rcases hC.exists_isMaxOn hCne
      (continuous_id.inner (𝕜 := ℝ) (continuous_const (y := u))).continuousOn with
      ⟨x₀, hx₀, hx₀max⟩
    have hsup : supportFn C u ≤ inner ℝ x₀ u := by
      rw [supportFn_le_iff hC hCne]
      exact fun x hx => hx₀max hx
    calc t * supportFn C u
        ≤ t * inner ℝ x₀ u := mul_le_mul_of_nonneg_left hsup ht
      _ = inner ℝ x₀ (t • u) := (inner_smul_right x₀ u t).symm
      _ ≤ supportFn C (t • u) := inner_le_supportFn hC hx₀ (t • u)

lemma eq_of_supportFn_eq {C₁ C₂ : Set R3}
    (hC₁ : IsCompact C₁) (hC₁_conv : Convex ℝ C₁) (hC₁_ne : C₁.Nonempty)
    (hC₂ : IsCompact C₂) (hC₂_conv : Convex ℝ C₂) (hC₂_ne : C₂.Nonempty)
    (heq : ∀ u : R3, supportFn C₁ u = supportFn C₂ u) :
    C₁ = C₂ := by
  have hsub : ∀ {A B : Set R3}, IsCompact A → Convex ℝ A → A.Nonempty →
      IsCompact B → B.Nonempty → (∀ u : R3, supportFn B u ≤ supportFn A u) → B ⊆ A := by
    intro A B hA hAconv hAne hB hBne hle x hxB
    by_contra hxA
    obtain ⟨f, u, hfu, hux⟩ :=
      geometric_hahn_banach_closed_point hAconv hA.isClosed hxA
    let n : R3 := (InnerProductSpace.toDual ℝ R3).symm f
    have hfn : ∀ y : R3, f y = inner ℝ y n := fun y => by
      have h1 : (InnerProductSpace.toDual ℝ R3 n) y = inner ℝ n y :=
        InnerProductSpace.toDual_apply_apply (𝕜 := ℝ) (E := R3) (x := n) (y := y)
      have h2 : InnerProductSpace.toDual ℝ R3 n = f :=
        (InnerProductSpace.toDual ℝ R3).apply_symm_apply f
      rw [h2] at h1
      rw [h1, real_inner_comm]
    have hA_le : supportFn A n ≤ u := by
      rw [supportFn_le_iff hA hAne]
      intro y hy
      rw [← hfn y]
      exact le_of_lt (hfu y hy)
    have hx_le : inner ℝ x n ≤ supportFn B n := inner_le_supportFn hB hxB n
    have hBn : supportFn B n ≤ supportFn A n := hle n
    rw [hfn x] at hux
    linarith
  exact Subset.antisymm
    (hsub hC₂ hC₂_conv hC₂_ne hC₁ hC₁_ne (fun u => (heq u).le))
    (hsub hC₁ hC₁_conv hC₁_ne hC₂ hC₂_ne (fun u => (heq u).ge))

end

end John

end Hadwiger3D
