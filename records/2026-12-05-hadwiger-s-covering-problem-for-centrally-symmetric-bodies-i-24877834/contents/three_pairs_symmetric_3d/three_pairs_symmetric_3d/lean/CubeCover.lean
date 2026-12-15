import Mathlib

/-!
Six explicitly placed cubes in the maximum norm. Coordinates are chosen so that
the omitted corners are the constant vectors 1 and -1. The ambient product
metric on `Fin 3 → ℝ` is the maximum of the three coordinate distances.
-/

namespace LassakSix

abbrev Point := Fin 3 → ℝ

/-- One center in each of the six mixed-sign octants, in opposite pairs. -/
noncomputable def center (δ : ℝ) (k : Fin 6) : Point :=
  let e := δ / 2
  ![![e,e,-e], ![e,-e,e], ![-e,e,e], ![-e,-e,e], ![-e,e,-e], ![e,-e,-e]] k

private lemma threeCoordinates {P : Fin 3 → Prop} (h : ∃ i, P i) :
    P 0 ∨ P 1 ∨ P 2 := by
  obtain ⟨i, hi⟩ := h
  fin_cases i <;> tauto

private lemma mixedChoice {P N : Fin 3 → Prop}
    (h : ∀ i, P i ∨ N i) (hp : ∃ i, P i) (hn : ∃ i, N i) :
    (P 0 ∧ P 1 ∧ N 2) ∨ (P 0 ∧ N 1 ∧ P 2) ∨ (N 0 ∧ P 1 ∧ P 2) ∨
    (N 0 ∧ N 1 ∧ P 2) ∨ (N 0 ∧ P 1 ∧ N 2) ∨ (P 0 ∧ N 1 ∧ N 2) := by
  have a := h 0
  have b := h 1
  have c := h 2
  have u := threeCoordinates hp
  have v := threeCoordinates hn
  tauto

private lemma dist_vec3_le {x : Point} {a b c r : ℝ} (hr : 0 ≤ r)
    (ha : dist (x 0) a ≤ r) (hb : dist (x 1) b ≤ r) (hc : dist (x 2) c ≤ r) :
    dist x ![a,b,c] ≤ r := by
  apply (dist_pi_le_iff hr).2
  intro i
  fin_cases i <;> assumption

/-- A point of the unit cube at distance at least δ from both opposite corners
belongs to one of the six specified closed balls of radius 1 - δ/2. -/
theorem cube_cover (x : Point) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hcube : ∀ i, |x i| ≤ 1) (hv : δ ≤ dist x (fun _ => 1))
    (hw : δ ≤ dist x (fun _ => -1)) :
    ∃ k : Fin 6, dist x (center δ k) ≤ 1 - δ / 2 := by
  let P := fun i : Fin 3 => dist (x i) (δ / 2) ≤ 1 - δ / 2
  let N := fun i : Fin 3 => dist (x i) (-(δ / 2)) ≤ 1 - δ / 2
  have posFits (i : Fin 3) (h : δ - 1 ≤ x i) : P i := by
    have hc := (abs_le.mp (hcube i)).2
    dsimp [P]
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith
  have negFits (i : Fin 3) (h : x i ≤ 1 - δ) : N i := by
    have hc := (abs_le.mp (hcube i)).1
    dsimp [N]
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith
  have eitherFits (i : Fin 3) : P i ∨ N i := by
    by_cases hi : δ - 1 ≤ x i
    · exact Or.inl (posFits i hi)
    · exact Or.inr (negFits i (by linarith))
  have hp : ∃ i, P i := by
    by_contra! h
    apply (not_lt_of_ge hw)
    apply (dist_pi_lt_iff hδ).2
    intro i
    have hi : x i < δ - 1 := lt_of_not_ge fun hi => h i (posFits i hi)
    have hc := (abs_le.mp (hcube i)).1
    change dist (x i) (-1 : ℝ) < δ
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hn : ∃ i, N i := by
    by_contra! h
    apply (not_lt_of_ge hv)
    apply (dist_pi_lt_iff hδ).2
    intro i
    have hi : 1 - δ < x i := lt_of_not_ge fun hi => h i (negFits i hi)
    have hc := (abs_le.mp (hcube i)).2
    change dist (x i) (1 : ℝ) < δ
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hr : 0 ≤ 1 - δ / 2 := by linarith
  rcases mixedChoice eitherFits hp hn with h | h | h | h | h | h
  · exact ⟨0, dist_vec3_le hr h.1 h.2.1 h.2.2⟩
  · exact ⟨1, dist_vec3_le hr h.1 h.2.1 h.2.2⟩
  · exact ⟨2, dist_vec3_le hr h.1 h.2.1 h.2.2⟩
  · exact ⟨3, dist_vec3_le hr h.1 h.2.1 h.2.2⟩
  · exact ⟨4, dist_vec3_le hr h.1 h.2.1 h.2.2⟩
  · exact ⟨5, dist_vec3_le hr h.1 h.2.1 h.2.2⟩

/-- Intersect the unit cube with the slab perpendicular to its positive body diagonal. -/
def sharpSlab (δ : ℝ) : Set Point :=
  {x | (∀ k, |x k| ≤ 1) ∧ |x 0 + x 1 + x 2| ≤ 3 * (1 - δ)}

private noncomputable def middle (δ : ℝ) : ℝ := min 1 (3 * (1 - δ))

/-- The truncated diagonal, three cyclic permutations, and their three opposites. -/
noncomputable def sharpPoint (δ : ℝ) : Fin 7 → Point :=
  let t := 1 - δ
  let u := middle δ
  ![![t, t, t], ![1, u, -1], ![-1, 1, u], ![u, -1, 1],
    ![-1, -u, 1], ![1, -1, -u], ![-u, 1, -1]]

private theorem middle_bounds {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) :
    1 - δ ≤ middle δ ∧ middle δ ≤ 1 ∧ middle δ ≤ 3 * (1 - δ) :=
  ⟨le_min (by linarith) (by linarith), min_le_left _ _, min_le_right _ _⟩

private theorem lastCoordinate (a b c : ℝ) : ![a, b, c] (2 : Fin 3) = c := rfl

theorem sharpPoint_mem {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (i : Fin 7) :
    sharpPoint δ i ∈ sharpSlab δ := by
  obtain ⟨hlo, hhi, hslab⟩ := middle_bounds hδ hδ'
  constructor
  · intro k
    fin_cases i <;> fin_cases k <;> norm_num [sharpPoint, lastCoordinate, abs_le] <;> constructor <;> linarith
  · fin_cases i <;> norm_num [sharpPoint, lastCoordinate, abs_le] <;> constructor <;> linarith

/-- Each point of the slab lies at least δ away from each omitted corner. -/
theorem sharpSlab_corner_distances {δ : ℝ} {x : Point} (hx : x ∈ sharpSlab δ) :
    δ ≤ dist x (fun _ => 1) ∧ δ ≤ dist x (fun _ => -1) := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp hx.2
  constructor <;> by_contra! h
  · have gap (k : Fin 3) := (dist_le_pi_dist x (fun _ => 1) k).trans_lt h
    have coord (k : Fin 3) := (abs_lt.mp (Real.dist_eq _ _ ▸ gap k)).1
    linarith [coord 0, coord 1, coord 2]
  · have gap (k : Fin 3) := (dist_le_pi_dist x (fun _ => -1) k).trans_lt h
    have coord (k : Fin 3) := (abs_lt.mp (Real.dist_eq _ _ ▸ gap k)).2
    linarith [coord 0, coord 1, coord 2]

/-- The diagonal witness attains the stated distance to the positive corner. -/
theorem sharpPoint_zero_corner_distance {δ : ℝ} (hδ : 0 ≤ δ) :
    dist (sharpPoint δ 0) (fun _ => 1) = δ := by
  have heq (k : Fin 3) : dist (sharpPoint δ 0 k) (1 : ℝ) = δ := by
    fin_cases k <;> simp [sharpPoint, abs_of_nonneg hδ]
  apply le_antisymm
  · exact (dist_pi_le_iff hδ).2 fun k => (heq k).le
  · exact (heq 0).ge.trans (dist_le_pi_dist (sharpPoint δ 0) (fun _ => 1) 0)

theorem sharpPoint_separated {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ 1)
    {i j : Fin 7} (hne : i ≠ j) :
    2 - δ ≤ dist (sharpPoint δ i) (sharpPoint δ j) := by
  obtain ⟨hlo, _, _⟩ := middle_bounds hδ hδ'
  by_contra! h
  have gap (k : Fin 3) := (dist_le_pi_dist (sharpPoint δ i) (sharpPoint δ j) k).trans_lt h
  have diff (k : Fin 3) := abs_lt.mp (Real.dist_eq _ _ ▸ gap k)
  have h0 := diff 0
  have h1 := diff 1
  have h2 := diff 2
  clear h diff gap
  fin_cases i <;> fin_cases j <;> first
    | exact (hne rfl).elim
    | norm_num [sharpPoint, lastCoordinate] at h0 h1 h2; linarith

/-- In any six-ball cover of the truncated cube, at least one radius is at least
`1 - δ / 2`. The radii and centers are unrestricted. -/
theorem sharpSlab_six_radius_lower_bound {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ 1)
    (c : Fin 6 → Point) (r : Fin 6 → ℝ)
    (hc : ∀ x ∈ sharpSlab δ, ∃ j, dist x (c j) ≤ r j) :
    ∃ j, 1 - δ / 2 ≤ r j := by
  choose slot hslot using fun i => hc (sharpPoint δ i) (sharpPoint_mem hδ hδ' i)
  obtain ⟨i, j, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt slot (by simp)
  refine ⟨slot j, ?_⟩
  have hi := hslot i
  rw [heq] at hi
  have hs := sharpPoint_separated hδ hδ' hne
  have ht := dist_triangle_right (sharpPoint δ i) (sharpPoint δ j) (c (slot j))
  linarith [hslot j]

/-- The exact minimum common radius of six balls covering the truncated cube. -/
theorem sharpSlab_cover_radius_iff {δ r : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    (∃ c : Fin 6 → Point, ∀ x ∈ sharpSlab δ, ∃ i, dist x (c i) ≤ r) ↔
      1 - δ / 2 ≤ r := by
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨_, hr⟩ := sharpSlab_six_radius_lower_bound hδ.le hδ1 c (fun _ => r) hc
    exact hr
  · intro hr
    refine ⟨center δ, ?_⟩
    intro x hx
    obtain ⟨hv, hw⟩ := sharpSlab_corner_distances hx
    obtain ⟨k, hk⟩ := cube_cover x δ hδ hδ1 hx.1 hv hw
    exact ⟨k, hk.trans hr⟩

#print axioms cube_cover
#print axioms sharpSlab_corner_distances
#print axioms sharpPoint_zero_corner_distance
#print axioms sharpPoint_mem
#print axioms sharpPoint_separated
#print axioms sharpSlab_six_radius_lower_bound
#print axioms sharpSlab_cover_radius_iff

end LassakSix
