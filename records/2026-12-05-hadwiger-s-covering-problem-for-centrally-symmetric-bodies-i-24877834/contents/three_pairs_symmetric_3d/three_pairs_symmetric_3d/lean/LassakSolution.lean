import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Solution.Lassak.RigidityAndMain

open Set

/-- **Three opposite pairs of smaller homothets (origin-symmetric form)**:
Every origin-symmetric (`K = -K`) compact convex subset `K ⊂ ℝ³` with nonempty interior
that is not a parallelepiped is covered by 3 symmetric pairs of smaller positive
homothetic copies `(r • K + v i) ∪ (r • K - v i)` with a single uniform ratio `r ∈ (0, 1)`. -/
theorem lassak_1984_origin_symmetric_3d
    (K : Set (EuclideanSpace ℝ (Fin 3)))
    (hK_compact : IsCompact K)
    (hK_convex : Convex ℝ K)
    (hK_interior : (interior K).Nonempty)
    (hK_symm : ∀ x, x ∈ K ↔ -x ∈ K)
    (hK_not_para : ¬ ∃ (A : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3))
      (b : EuclideanSpace ℝ (Fin 3)),
      K = (fun x => A x + b) '' {x : EuclideanSpace ℝ (Fin 3) | ∀ i : Fin 3, |x i| ≤ 1}) :
    ∃ (r : ℝ), 0 < r ∧ r < 1 ∧
      ∃ (v : Fin 3 → EuclideanSpace ℝ (Fin 3)),
        K ⊆ ⋃ i : Fin 3, ((fun x => r • x + v i) '' K ∪ (fun x => r • x - v i) '' K) :=
  Hadwiger3D.Lassak.lassak_1984_centrally_symmetric_3d_main
    ⟨hK_compact, hK_convex, hK_interior⟩ hK_symm hK_not_para

private lemma translate_origin_symm
    (K : Set (EuclideanSpace ℝ (Fin 3)))
    (hK_compact : IsCompact K)
    (hK_convex : Convex ℝ K)
    (hK_interior : (interior K).Nonempty)
    (c : EuclideanSpace ℝ (Fin 3))
    (hK_symm : ∀ x, c + x ∈ K ↔ c - x ∈ K)
    (hK_not_para : ¬ Hadwiger3D.IsParallelepiped K) :
    let K₀ : Set (EuclideanSpace ℝ (Fin 3)) := (fun x => x - c) '' K
    Hadwiger3D.IsConvexBody K₀ ∧
    (∀ y, y ∈ K₀ ↔ -y ∈ K₀) ∧
    ¬ Hadwiger3D.IsParallelepiped K₀ := by
  let K₀ : Set (EuclideanSpace ℝ (Fin 3)) := (fun x => x - c) '' K
  have hK₀_eq : K₀ = (fun x => (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3))) x + (-c)) '' K := by
    ext y; simp [K₀, sub_eq_add_neg]
  let e : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3) := Homeomorph.addRight (-c)
  have hK₀_e : K₀ = e '' K := by ext y; simp [K₀, e, sub_eq_add_neg]
  have hK₀_body : Hadwiger3D.IsConvexBody K₀ := by
    refine ⟨hK_compact.image (continuous_id.sub continuous_const), ?_, ?_⟩
    · intro x hx y hy a b ha hb hab
      obtain ⟨x', hx', rfl⟩ := hx
      obtain ⟨y', hy', rfl⟩ := hy
      refine ⟨a • x' + b • y', hK_convex hx' hy' ha hb hab, ?_⟩
      dsimp only
      have hc : a • c + b • c = c := by rw [← add_smul, hab, one_smul]
      rw [smul_sub, smul_sub, show a • x' + b • y' - c = a • x' + b • y' - (a • c + b • c) by rw [hc]]
      abel
    · rw [hK₀_e, ← e.image_interior]
      exact hK_interior.image e
  have hK₀_symm : ∀ y, y ∈ K₀ ↔ -y ∈ K₀ := by
    intro y
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨c - (x - c), (hK_symm (x - c)).mp (by simpa [add_sub_cancel] using hx), ?_⟩
      module
    · rintro ⟨x, hx, hxy⟩
      have hx_eq : x = c - y := by
        have := congrArg (fun z => z + c) hxy
        have h1 : x - c + c = x := sub_add_cancel x c
        rw [h1] at this
        rw [this]; abel
      rw [hx_eq] at hx
      exact ⟨c + y, (hK_symm y).mpr hx, add_sub_cancel_left c y⟩
  have hK₀_not_para : ¬ Hadwiger3D.IsParallelepiped K₀ := by
    rw [hK₀_eq]
    exact fun hP => hK_not_para ((Hadwiger3D.John.isParallelepiped_image_affine_iff K
      (ContinuousLinearEquiv.refl ℝ _) (-c)).mp hP)
  exact ⟨hK₀_body, hK₀_symm, hK₀_not_para⟩

/-- **Six smaller homothets for centrally symmetric non-parallelepipeds in ℝ³
(arbitrary center)**:
Every centrally symmetric compact convex subset `K ⊂ ℝ³` with nonempty interior that is
not a parallelepiped can be covered by 6 smaller positive homothetic copies of itself
with a single uniform ratio `r ∈ (0, 1)`. -/
theorem lassak_1984_centrally_symmetric_3d
    (K : Set (EuclideanSpace ℝ (Fin 3)))
    (hK_compact : IsCompact K)
    (hK_convex : Convex ℝ K)
    (hK_interior : (interior K).Nonempty)
    (c : EuclideanSpace ℝ (Fin 3))
    (hK_symm : ∀ x, c + x ∈ K ↔ c - x ∈ K)
    (hK_not_para : ¬ ∃ (A : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3))
      (b : EuclideanSpace ℝ (Fin 3)),
      K = (fun x => A x + b) '' {x : EuclideanSpace ℝ (Fin 3) | ∀ i : Fin 3, |x i| ≤ 1}) :
    ∃ (r : ℝ), 0 < r ∧ r < 1 ∧
      ∃ (v : Fin 6 → EuclideanSpace ℝ (Fin 3)),
        K ⊆ ⋃ i : Fin 6, (fun x => r • x + v i) '' K := by
  let K₀ : Set (EuclideanSpace ℝ (Fin 3)) := (fun x => x - c) '' K
  obtain ⟨hK₀_body, hK₀_symm, hK₀_not_para⟩ :=
    translate_origin_symm K hK_compact hK_convex hK_interior c hK_symm hK_not_para
  obtain ⟨r, hr0, hr1, w, hcov⟩ :=
    Hadwiger3D.Lassak.lassak_1984_centrally_symmetric_3d_main hK₀_body hK₀_symm hK₀_not_para
  let v : Fin 6 → EuclideanSpace ℝ (Fin 3) := fun j =>
    if h : j.val < 3 then (1 - r) • c + w ⟨j.val, h⟩
    else (1 - r) • c - w ⟨j.val - 3, by omega⟩
  refine ⟨r, hr0, hr1, v, ?_⟩
  intro x hxK
  have hx₀ : x - c ∈ K₀ := ⟨x, hxK, rfl⟩
  have hmem := hcov hx₀
  rw [mem_iUnion] at hmem ⊢
  obtain ⟨i, hi | hi⟩ := hmem
  · obtain ⟨y₀, ⟨y, hyK, rfl⟩, hy_eq⟩ := hi
    refine ⟨⟨i.val, by omega⟩, y, hyK, ?_⟩
    have hlt : i.val < 3 := i.isLt
    simp only [v, hlt, ↓reduceDIte]
    have hsub : x = r • (y - c) + w i + c := eq_add_of_sub_eq hy_eq.symm
    rw [hsub, smul_sub, sub_smul, one_smul]; abel
  · obtain ⟨y₀, ⟨y, hyK, rfl⟩, hy_eq⟩ := hi
    refine ⟨⟨i.val + 3, by omega⟩, y, hyK, ?_⟩
    have hnot : ¬ (i.val + 3 < 3) := by omega
    simp only [v, hnot, ↓reduceDIte]
    have hidx : (⟨i.val + 3 - 3, by omega⟩ : Fin 3) = i := Fin.ext (by dsimp only; omega)
    rw [hidx]
    have hsub : x = r • (y - c) - w i + c := eq_add_of_sub_eq hy_eq.symm
    rw [hsub, smul_sub, sub_smul, one_smul]; abel

/-- **Three pairs of opposite directions (illumination form)**:
Every centrally symmetric compact convex subset `K ⊂ ℝ³` with nonempty interior that is
not a parallelepiped is illuminated by 3 pairs of opposite nonzero directions `{±d₁, ±d₂, ±d₃}`. -/
theorem lassak_1984_three_opposite_pairs_illumination
    (K : Set (EuclideanSpace ℝ (Fin 3)))
    (hK_compact : IsCompact K)
    (hK_convex : Convex ℝ K)
    (hK_interior : (interior K).Nonempty)
    (c : EuclideanSpace ℝ (Fin 3))
    (hK_symm : ∀ x, c + x ∈ K ↔ c - x ∈ K)
    (hK_not_para : ¬ ∃ (A : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3))
      (b : EuclideanSpace ℝ (Fin 3)),
      K = (fun x => A x + b) '' {x : EuclideanSpace ℝ (Fin 3) | ∀ i : Fin 3, |x i| ≤ 1}) :
    ∃ (d : Fin 3 → EuclideanSpace ℝ (Fin 3)), (∀ i, d i ≠ 0) ∧
      ∀ x ∈ frontier K, ∃ i : Fin 3,
        (∃ t : ℝ, 0 < t ∧ x + t • d i ∈ interior K) ∨
        (∃ t : ℝ, 0 < t ∧ x + t • (-d i) ∈ interior K) := by
  let K₀ : Set (EuclideanSpace ℝ (Fin 3)) := (fun x => x - c) '' K
  obtain ⟨hK₀_body, hK₀_symm, hK₀_not_para⟩ :=
    translate_origin_symm K hK_compact hK_convex hK_interior c hK_symm hK_not_para
  obtain ⟨d, hd_ne, hill⟩ :=
    Hadwiger3D.Lassak.lassak_1984_three_opposite_pairs hK₀_body hK₀_symm hK₀_not_para
  let e : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3) := Homeomorph.addRight (-c)
  have hK₀_e : K₀ = e '' K := by ext y; simp [K₀, e, sub_eq_add_neg]
  have hpull_int : ∀ z, z - c ∈ interior K₀ → z ∈ interior K := by
    intro z hz
    rw [hK₀_e, ← e.image_interior] at hz
    obtain ⟨w, hw_int, hweq⟩ := hz
    have hzw : w = z := by
      have : w + (-c) = z - c := hweq
      rw [← sub_eq_add_neg] at this
      exact sub_left_inj.mp this
    exact hzw ▸ hw_int
  refine ⟨d, hd_ne, ?_⟩
  intro x hx_fr
  have hx₀_fr : x - c ∈ frontier K₀ := by
    rw [hK₀_e, ← e.image_frontier]
    exact ⟨x, hx_fr, by simp [e, sub_eq_add_neg]⟩
  obtain ⟨i, ⟨_, t, ht, hxt⟩ | ⟨_, t, ht, hxt⟩⟩ := hill (x - c) hx₀_fr
  · refine ⟨i, Or.inl ⟨t, ht, hpull_int (x + t • d i) ?_⟩⟩
    have heq : x + t • d i - c = x - c + t • d i := by abel
    rwa [heq]
  · refine ⟨i, Or.inr ⟨t, ht, hpull_int (x + t • (-d i)) ?_⟩⟩
    have heq : x + t • (-d i) - c = x - c + t • (-d i) := by abel
    rwa [heq]

/-- **Matching Lower Bound (`c_±(K) ≥ 6`)**:
No compact convex subset `K ⊂ ℝ³` with nonempty interior is illuminated by 2 pairs of
opposite directions `{±u₁, ±u₂}`. Combined with `lassak_1984_three_opposite_pairs_illumination`,
this determines `c_±(K) = 6` for every non-parallelepiped centrally symmetric convex body in `ℝ³`. -/
theorem lassak_1984_two_opposite_pairs_insufficient
    (K : Set (EuclideanSpace ℝ (Fin 3)))
    (hK_compact : IsCompact K)
    (hK_convex : Convex ℝ K)
    (hK_interior : (interior K).Nonempty)
    (u₁ u₂ : EuclideanSpace ℝ (Fin 3)) :
    ∃ x ∈ frontier K,
      (¬ ∃ t : ℝ, 0 < t ∧ x + t • u₁ ∈ interior K) ∧
      (¬ ∃ t : ℝ, 0 < t ∧ x + t • (-u₁) ∈ interior K) ∧
      (¬ ∃ t : ℝ, 0 < t ∧ x + t • u₂ ∈ interior K) ∧
      (¬ ∃ t : ℝ, 0 < t ∧ x + t • (-u₂) ∈ interior K) := by
  obtain ⟨p₀, hp₀⟩ := hK_interior
  let e : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3) := Homeomorph.addRight (-p₀)
  let K₀ : Set (EuclideanSpace ℝ (Fin 3)) := e '' K
  have hK₀_body : Hadwiger3D.IsConvexBody K₀ := by
    refine ⟨hK_compact.image e.continuous, ?_, ?_⟩
    · intro x hx y hy a b ha hb hab
      obtain ⟨x', hx', rfl⟩ := hx
      obtain ⟨y', hy', rfl⟩ := hy
      refine ⟨a • x' + b • y', hK_convex hx' hy' ha hb hab, ?_⟩
      change (a • x' + b • y') + (-p₀) = a • (x' + (-p₀)) + b • (y' + (-p₀))
      have hp : a • (-p₀) + b • (-p₀) = -p₀ := by rw [← add_smul, hab, one_smul]
      rw [smul_add, smul_add, show a • x' + b • y' + (-p₀) = a • x' + b • y' + (a • (-p₀) + b • (-p₀)) by rw [hp]]
      abel
    · rw [show K₀ = e '' K from rfl, ← e.image_interior]
      exact ⟨e p₀, p₀, hp₀, rfl⟩
  have h0_K₀ : (0 : EuclideanSpace ℝ (Fin 3)) ∈ interior K₀ := by
    rw [show K₀ = e '' K from rfl, ← e.image_interior]
    exact ⟨p₀, hp₀, by simp [e]⟩
  obtain ⟨x₀, hx₀_fr, hn1, hnn1, hn2, hnn2⟩ :=
    Hadwiger3D.Lassak.two_opposite_pairs_insufficient hK₀_body h0_K₀ u₁ u₂
  have hfr_eq : frontier K₀ = e '' frontier K := (e.image_frontier K).symm
  rw [hfr_eq] at hx₀_fr
  obtain ⟨x, hx_fr, rfl⟩ := hx₀_fr
  have hlift : ∀ u : EuclideanSpace ℝ (Fin 3), ¬ Hadwiger3D.Illuminates K₀ u (e x) →
      ¬ ∃ t : ℝ, 0 < t ∧ x + t • u ∈ interior K := by
    intro u hnot ⟨t, ht, hxt⟩
    by_cases hu0 : u = 0
    · rw [hu0, smul_zero, add_zero] at hxt
      exact hx_fr.2 hxt
    · apply hnot
      refine ⟨hu0, t, ht, ?_⟩
      rw [show K₀ = e '' K from rfl, ← e.image_interior]
      refine ⟨x + t • u, hxt, ?_⟩
      change (x + t • u) + (-p₀) = (x + (-p₀)) + t • u
      abel
  exact ⟨x, hx_fr, hlift u₁ hn1, hlift (-u₁) hnn1, hlift u₂ hn2, hlift (-u₂) hnn2⟩
