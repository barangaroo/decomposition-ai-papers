import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Topology.MetricSpace.Basic

/-!
# Elementary special cases of the Lian–Xue boundary-vertex conjecture

Lian and Xue (`arXiv:2606.14584`, Conjecture 3.3 in v1, Conjecture 3.4 in v3) conjecture that if
$K$ is an inclusion-minimal covering body for a full-rank lattice $\Lambda$ and $t + Q \subseteq K$
for a full-dimensional $\Lambda$-lattice polytope $Q$, then every vertex of $t + Q$ lies on
$\partial K$. This file states that conclusion for a fixed pair $(K, \Lambda)$ as
`LianXueBoundaryProperty` and proves it in some elementary special cases.

**None of the theorems below uses minimality.** They are statements about convex bodies with a
tiling-type or width-type property; they do not touch the hard case of the conjecture.

1. `lianXueForBody_iff_rootContact_span_ne_top`: the boundary property holds iff at every interior
   point $c$ of $K$ the root contact set $(K - c) \cap \Lambda$ does not span $\mathbb{R}^n$.
2. `lianXue_of_disjoint_interior_translates`: the boundary property holds for every convex body
   whose nonzero $\Lambda$-translates have interiors disjoint from $\operatorname{int}(K)$
   (convex lattice tiles), for any subtraction-closed $\Lambda$.
3. `lianXue_of_surjective_tile_projection`: the same when a surjective open linear map sends $K$
   onto a body with disjoint-interior translates; `lianXue_of_lattice_width_le_one`: the same for
   $\Lambda = \mathbb{Z}^n$ when $K$ has width $\le 1$ along some nonzero integer vector.
4. `reeve3D_satisfies_lianXue`, `reeve4DSym_satisfies_lianXue`: the bodies of Lian–Xue
   (`arXiv:2606.14584` v3, Theorems 1.2 and 1.3) have width $1$ along a coordinate, so they have
   the boundary property. Their minimality is the cited theorem and is not used here.
5. `unitCube_disjoint_interior_of_no_short_lattice`: if $\Lambda \cap (-1, 1)^n \subseteq \{0\}$
   then the open translates $(0,1)^n + z$, $z \in \Lambda$, are pairwise disjoint. (For a minimal
   covering parallelotope the hypothesis follows from the vertex condition of
   Codenotti–Freyer–Krivokuća, `arXiv:2606.14442` Cor. 2.5, eq. (2.8); see also Lian–Xue v3,
   Lemma 3.7. That step is a prose argument and is not formalized here.)
6. `openRay_minimality_certificate`: soundness of an open vertex-ray certificate for inclusion
   minimality; `faryTriangle_not_minimal`: Fáry's covering triangle is not minimal (control).

No `sorry`, no `native_decide`; `#print axioms` at the end of the file.
-/

namespace X58MinimalCovering

open Set Pointwise

/-- Ambient $n$-dimensional Euclidean coordinate space $\mathbb{R}^n$. -/
abbrev Space (n : ℕ) := Fin n → ℝ

/-- Canonical embedding of an integer vector $z \in \mathbb{Z}^n$ into $\mathbb{R}^n$. -/
def intVec {n : ℕ} (z : Fin n → ℤ) : Space n := fun i ↦ (z i : ℝ)

/-- Standard integer lattice $\mathbb{Z}^n \subset \mathbb{R}^n$ as a set. -/
def stdZLattice (n : ℕ) : Set (Space n) := Set.range (intVec (n := n))

/-- A compact convex body in $\mathbb{R}^n$ with nonempty interior ($\mathcal{K}^n$). -/
def IsConvexBody {n : ℕ} (K : Set (Space n)) : Prop :=
  IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty

/-- Lattice covering condition $K + \Lambda = \mathbb{R}^n$. -/
def LatticeCovers {n : ℕ} (Λ K : Set (Space n)) : Prop :=
  ∀ y : Space n, ∃ z ∈ Λ, y - z ∈ K

/-- Lian–Xue (`arXiv:2606.14584`) & Codenotti–Freyer–Krivokuća (`arXiv:2606.14442`):
$K$ is an inclusion-minimal covering body with respect to $\Lambda$ if $K \in \mathcal{K}^n$ covers
$\mathbb{R}^n$ by $\Lambda$ and no proper compact convex subset $K' \subsetneq K$ covers $\mathbb{R}^n$. -/
def IsMinimalCoveringBody {n : ℕ} (Λ K : Set (Space n)) : Prop :=
  IsConvexBody K ∧ LatticeCovers Λ K ∧
    ∀ K' : Set (Space n), IsCompact K' → Convex ℝ K' → K' ⊂ K → ¬ LatticeCovers Λ K'

/-- The boundary-vertex property for a fixed pair $(K, \Lambda)$: for every finite set $V \subset \Lambda$
whose differences span $\mathbb{R}^n$ ($\dim \operatorname{conv}(V) = n$) and every shift $t \in \mathbb{R}^n$
with $t + \operatorname{conv}(V) \subseteq K$, all vertices $t + v$ ($v \in V$) lie on $\partial K$. -/
def LianXueBoundaryProperty {n : ℕ} (Λ K : Set (Space n)) : Prop :=
  ∀ (V : Finset (Space n)) (t : Space n),
    (↑V : Set (Space n)) ⊆ Λ →
    V.Nonempty →
    (∀ v₀ ∈ V, Submodule.span ℝ {u : Space n | ∃ v ∈ V, u = v - v₀} = ⊤) →
    (∀ x ∈ convexHull ℝ (V : Set (Space n)), t + x ∈ K) →
    ∀ v ∈ V, t + v ∈ frontier K

/-- **Lian–Xue boundary-vertex conjecture** (`arXiv:2606.14584` Conj. 3.3 in v1 / Conj. 3.4 in v3)
stated over Mathlib's full-rank discrete `IsZLattice ℝ L`. Defined only; no theorem below uses it. -/
def LianXueConjecture (n : ℕ) : Prop :=
  ∀ (L : Submodule ℤ (Space n)) [DiscreteTopology L] [IsZLattice ℝ L] (K : Set (Space n)),
    IsMinimalCoveringBody (L : Set (Space n)) K →
    LianXueBoundaryProperty (L : Set (Space n)) K

/-! ### Helper Topological & Metric Lemmas on `Space n` -/

lemma mem_frontier_of_mem_of_not_mem_interior {n : ℕ} {K : Set (Space n)} {p : Space n}
    (hpK : p ∈ K) (hpInt : p ∉ interior K) : p ∈ frontier K :=
  ⟨subset_closure hpK, hpInt⟩

lemma exists_ball_of_mem_interior {n : ℕ} {K : Set (Space n)} {c : Space n}
    (hc : c ∈ interior K) : ∃ ε : ℝ, 0 < ε ∧ ∀ y : Space n, dist y c < ε → y ∈ K := by
  have hev : ∀ᶠ y : Space n in nhds c, y ∈ K :=
    Filter.mem_of_superset (isOpen_interior.mem_nhds hc) interior_subset
  exact Metric.eventually_nhds_iff.mp hev

/-! ### 1. Root-Contact Span Equivalence (All Dimensions $n \ge 1$) -/

/-- Lian–Xue's root contact set $\mathcal{Z}_K(c) = \{z \in \Lambda : c + z \in K\}$. -/
def rootContactSet {n : ℕ} (Λ K : Set (Space n)) (c : Space n) : Set (Space n) :=
  {z : Space n | z ∈ Λ ∧ c + z ∈ K}

/-- **Theorem 1 (Root-Contact Span Equivalence):** For any convex set $K \subset \mathbb{R}^n$
and additive subgroup $\Lambda \subset \mathbb{R}^n$ ($0 \in \Lambda$, closed under subtraction),
`LianXueBoundaryProperty Λ K` holds **if and only if** at every interior point $c \in \operatorname{int}(K)$,
the root contact set $\mathcal{Z}_K(c) = (K - c) \cap \Lambda$ fails to span $\mathbb{R}^n$. -/
theorem lianXueForBody_iff_rootContact_span_ne_top {n : ℕ} (L : AddSubgroup (Space n))
    {K : Set (Space n)} (hK_conv : Convex ℝ K) :
    LianXueBoundaryProperty (L : Set (Space n)) K ↔
      ∀ c ∈ interior K, Submodule.span ℝ (rootContactSet (L : Set (Space n)) K c) ≠ ⊤ := by
  classical
  constructor
  · intro hLX c hcInt hSpanTop
    have h_mem : ∀ i : Fin n, (Pi.single i (1 : ℝ) : Space n) ∈
        Submodule.span ℝ (rootContactSet (L : Set (Space n)) K c) := by
      intro i
      rw [hSpanTop]
      trivial
    choose S_i hS_i_sub hS_i_span using fun i : Fin n ↦
      Submodule.mem_span_finite_of_mem_span (h_mem i)
    let V : Finset (Space n) := insert 0 (Finset.univ.biUnion S_i)
    have h0V : (0 : Space n) ∈ V := Finset.mem_insert_self 0 _
    have hV_sub_rc : (↑V : Set (Space n)) ⊆ rootContactSet (L : Set (Space n)) K c := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact ⟨L.zero_mem, by simpa using interior_subset hcInt⟩
      · rcases Finset.mem_biUnion.mp hz' with ⟨i, _, hzi⟩
        exact hS_i_sub i hzi
    have hV_lat : (↑V : Set (Space n)) ⊆ (L : Set (Space n)) := fun z hz ↦ (hV_sub_rc hz).1
    have hV_in_K : ∀ x ∈ convexHull ℝ (V : Set (Space n)), c + x ∈ K := by
      have h_img : convexHull ℝ (V : Set (Space n)) ⊆ {x : Space n | c + x ∈ K} := by
        refine convexHull_min (fun z hz ↦ (hV_sub_rc hz).2) ?_
        intro x hx y hy a b ha hb hab
        have hcx : c + (a • x + b • y) = a • (c + x) + b • (c + y) := by
          ext j
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          calc
            c j + (a * x j + b * y j) = (a + b) * c j + (a * x j + b * y j) := by rw [hab, one_mul]
            _ = a * (c j + x j) + b * (c j + y j) := by ring
        change c + (a • x + b • y) ∈ K
        rw [hcx]
        exact hK_conv hx hy ha hb hab
      exact fun x hx ↦ h_img hx
    have hV_span : ∀ v₀ ∈ V, Submodule.span ℝ {u : Space n | ∃ v ∈ V, u = v - v₀} = ⊤ := by
      intro v₀ hv₀
      rw [eq_top_iff]
      intro w _
      have hw_sum : w = ∑ i : Fin n, w i • (Pi.single i (1 : ℝ) : Space n) := by
        ext j
        simp [Pi.single_apply]
      rw [hw_sum]
      refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ (w i) ?_
      have hSub : (↑(S_i i) : Set (Space n)) ⊆
          (Submodule.span ℝ {u : Space n | ∃ v ∈ V, u = v - v₀} : Set (Space n)) := by
        intro z hz
        have hzV : z ∈ V :=
          Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hz⟩)
        have h1 : z - v₀ ∈ Submodule.span ℝ {u : Space n | ∃ v ∈ V, u = v - v₀} :=
          Submodule.subset_span ⟨z, hzV, rfl⟩
        have h2 : (0 : Space n) - v₀ ∈ Submodule.span ℝ {u : Space n | ∃ v ∈ V, u = v - v₀} :=
          Submodule.subset_span ⟨0, h0V, rfl⟩
        have hdiff : z = (z - v₀) - (0 - v₀) := by abel
        rw [hdiff]
        exact Submodule.sub_mem _ h1 h2
      exact (Submodule.span_le.mpr hSub) (hS_i_span i)
    have h_bd := hLX V c hV_lat ⟨0, h0V⟩ hV_span hV_in_K 0 h0V
    rw [add_zero] at h_bd
    exact h_bd.2 hcInt
  · intro hNoSpan V t hVL _ hVspan hVinK v₀ hv₀
    have hv₀K : t + v₀ ∈ K := hVinK v₀ (subset_convexHull ℝ (V : Set (Space n)) hv₀)
    refine mem_frontier_of_mem_of_not_mem_interior hv₀K ?_
    intro hcInt
    apply hNoSpan (t + v₀) hcInt
    rw [eq_top_iff, ← hVspan v₀ hv₀]
    refine Submodule.span_mono ?_
    rintro u ⟨v, hvV, rfl⟩
    refine ⟨L.sub_mem (hVL hvV) (hVL hv₀), ?_⟩
    have h_eq : (t + v₀) + (v - v₀) = t + v := by abel
    rw [h_eq]
    exact hVinK v (subset_convexHull ℝ (V : Set (Space n)) hvV)

/-! ### 2. Disjoint-Interior Translates Theorem (All Parallelohedra & Lattice Tiles, $n \ge 1$) -/

/-- Key topological lemma: if $K$ is convex and $c \in \operatorname{int}(K) \cap (K + z)$, then
$\operatorname{int}(K) \cap \operatorname{int}(K + z)$ is nonempty. -/
lemma nonempty_inter_interior_translate {n : ℕ} {K : Set (Space n)} (hK_conv : Convex ℝ K)
    (hK_int : (interior K).Nonempty) {c z : Space n} (hcInt : c ∈ interior K)
    (hcz : c - z ∈ K) :
    (interior K ∩ ((fun x ↦ x + z) '' interior K)).Nonempty := by
  rcases hK_int with ⟨p₀, hp₀⟩
  have hline_cont : Continuous (fun s : ℝ ↦ (c - z) + s • (p₀ - (c - z)) + z) := by fun_prop
  have h0 : (c - z) + (0 : ℝ) • (p₀ - (c - z)) + z ∈ interior K := by
    simpa using hcInt
  have hev : ∀ᶠ s : ℝ in nhds 0, (c - z) + s • (p₀ - (c - z)) + z ∈ interior K :=
    hline_cont.tendsto 0 |>.eventually (isOpen_interior.mem_nhds h0)
  rcases (Metric.eventually_nhds_iff.mp hev) with ⟨δ, hδ_pos, hδ⟩
  let s : ℝ := min (δ / 2) (1 / 2)
  have hs_pos : 0 < s := lt_min (half_pos hδ_pos) (by norm_num)
  have hs_le_one : s ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have hs_dist : dist s 0 < δ := by
    rw [Real.dist_0_eq_abs, abs_of_pos hs_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
  have hy_in_intK : (c - z) + s • (p₀ - (c - z)) + z ∈ interior K := hδ hs_dist
  have h_sub_in_intK : (c - z) + s • (p₀ - (c - z)) ∈ interior K :=
    hK_conv.add_smul_sub_mem_interior hcz hp₀ ⟨hs_pos, hs_le_one⟩
  exact ⟨(c - z) + s • (p₀ - (c - z)) + z, hy_in_intK,
    ⟨(c - z) + s • (p₀ - (c - z)), h_sub_in_intK, rfl⟩⟩

/-- **Theorem 2 (convex lattice tiles, $n \ge 1$):**
If $K \subset \mathbb{R}^n$ ($n \ge 1$) is a convex body whose nonzero $\Lambda$-translates have
interiors disjoint from $\operatorname{int}(K)$, then `LianXueBoundaryProperty Λ K` holds.
(This covers convex lattice tiles, e.g. parallelohedra. Minimality is not used.) -/
theorem lianXue_of_disjoint_interior_translates {n : ℕ} (hn : 0 < n) (Λ : Set (Space n))
    (hΛ_sub : ∀ {x y}, x ∈ Λ → y ∈ Λ → x - y ∈ Λ)
    {K : Set (Space n)} (hK : IsConvexBody K)
    (hDisj : ∀ z ∈ Λ, z ≠ 0 → Disjoint (interior K) ((fun x ↦ x + z) '' interior K)) :
    LianXueBoundaryProperty Λ K := by
  intro V t hVL _ hVspan hVinK v₀ hv₀
  have hv₀K : t + v₀ ∈ K := hVinK v₀ (subset_convexHull ℝ (V : Set (Space n)) hv₀)
  refine mem_frontier_of_mem_of_not_mem_interior hv₀K ?_
  intro hcInt
  have h_exists_ne : ∃ v₁ ∈ V, v₁ ≠ v₀ := by
    by_contra! h_all_eq
    have h_empty : {u : Space n | ∃ v ∈ V, u = v - v₀} ⊆ ({0} : Set (Space n)) := by
      rintro u ⟨v, hv, rfl⟩
      simp [h_all_eq v hv]
    have h_bot : Submodule.span ℝ {u : Space n | ∃ v ∈ V, u = v - v₀} ≤ ⊥ := by
      refine (Submodule.span_mono h_empty).trans ?_
      simp
    rw [hVspan v₀ hv₀] at h_bot
    let i₀ : Fin n := ⟨0, hn⟩
    have h1 : (Pi.single i₀ (1 : ℝ) : Space n) ∈ (⊤ : Submodule ℝ (Space n)) := trivial
    have h0 : (Pi.single i₀ (1 : ℝ) : Space n) = 0 := (Submodule.mem_bot ℝ).mp (h_bot h1)
    have h10 : (1 : ℝ) = 0 := by simpa using congr_fun h0 i₀
    norm_num at h10
  rcases h_exists_ne with ⟨v₁, hv₁V, hv₁_ne⟩
  let z : Space n := v₀ - v₁
  have hzΛ : z ∈ Λ := hΛ_sub (hVL hv₀) (hVL hv₁V)
  have hz_ne : z ≠ 0 := sub_ne_zero.mpr hv₁_ne.symm
  have hcz : (t + v₀) - z ∈ K := by
    have heq : (t + v₀) - z = t + v₁ := by simp [z]; abel
    rw [heq]
    exact hVinK v₁ (subset_convexHull ℝ (V : Set (Space n)) hv₁V)
  rcases nonempty_inter_interior_translate hK.2.1 hK.2.2 hcInt hcz with ⟨y, hy1, hy2⟩
  exact Set.disjoint_left.mp (hDisj z hzΛ hz_ne) hy1 hy2

/-! ### 3. Surjective Tile-Projection & Lattice-Width-1 Theorem (All Dimensions $n \ge 1$) -/

/-- **Theorem 3a (surjective tile projection, $n \ge k \ge 1$):**
If $\pi : \mathbb{R}^n \to \mathbb{R}^k$ ($k \ge 1$) is a surjective open linear map sending $\Lambda$
into $\Lambda'$ such that $\pi(K)$ has disjoint interior $\Lambda'$-translates, then $(K, \Lambda)$
satisfies `LianXueBoundaryProperty`. (Applications to prisms over convex tiles and to Cayley sums
are prose arguments, not formalized here.) -/
theorem lianXue_of_surjective_tile_projection {n k : ℕ} (hk : 0 < k)
    (Λ : Set (Space n)) (Λ' : Set (Space k))
    (hΛ'_sub : ∀ {x y}, x ∈ Λ' → y ∈ Λ' → x - y ∈ Λ')
    (π : Space n →ₗ[ℝ] Space k) (hπ_surj : Function.Surjective π)
    (hπ_open : IsOpenMap π) (hπ_lat : ∀ z ∈ Λ, π z ∈ Λ')
    {K : Set (Space n)} (hK : IsConvexBody K)
    (hDisj' : ∀ w ∈ Λ', w ≠ 0 →
      Disjoint (interior (π '' K)) ((fun y ↦ y + w) '' interior (π '' K))) :
    LianXueBoundaryProperty Λ K := by
  intro V t hVL _ hVspan hVinK v₀ hv₀
  have hv₀K : t + v₀ ∈ K := hVinK v₀ (subset_convexHull ℝ (V : Set (Space n)) hv₀)
  refine mem_frontier_of_mem_of_not_mem_interior hv₀K ?_
  intro hcInt
  have h_exists_proj_ne : ∃ v₁ ∈ V, π v₁ ≠ π v₀ := by
    by_contra! h_all
    let i₀ : Fin k := ⟨0, hk⟩
    rcases hπ_surj (Pi.single i₀ (1 : ℝ)) with ⟨u₀, hu₀⟩
    have hu₀_mem : u₀ ∈ Submodule.span ℝ {u : Space n | ∃ v ∈ V, u = v - v₀} := by
      rw [hVspan v₀ hv₀]; trivial
    have hker : Submodule.span ℝ {u : Space n | ∃ v ∈ V, u = v - v₀} ≤ LinearMap.ker π := by
      refine Submodule.span_le.mpr ?_
      rintro u ⟨v, hv, rfl⟩
      simp [LinearMap.mem_ker, map_sub, h_all v hv]
    have hzero : π u₀ = 0 := LinearMap.mem_ker.mp (hker hu₀_mem)
    rw [hu₀] at hzero
    have h10 : (1 : ℝ) = 0 := by simpa using congr_fun hzero i₀
    norm_num at h10
  rcases h_exists_proj_ne with ⟨v₁, hv₁V, hπ_ne⟩
  let w : Space k := π v₀ - π v₁
  have hwΛ' : w ∈ Λ' := hΛ'_sub (hπ_lat v₀ (hVL hv₀)) (hπ_lat v₁ (hVL hv₁V))
  have hw_ne : w ≠ 0 := sub_ne_zero.mpr hπ_ne.symm
  have hπc_int : π (t + v₀) ∈ interior (π '' K) :=
    (hπ_open.image_interior_subset K) ⟨t + v₀, hcInt, rfl⟩
  have hπK_conv : Convex ℝ (π '' K) := hK.2.1.linear_image π
  have hπK_int : (interior (π '' K)).Nonempty := ⟨π (t + v₀), hπc_int⟩
  have hπcz : π (t + v₀) - w ∈ π '' K := by
    refine ⟨t + v₁, hVinK v₁ (subset_convexHull ℝ (V : Set (Space n)) hv₁V), ?_⟩
    simp [w, map_add]
    abel
  rcases nonempty_inter_interior_translate hπK_conv hπK_int hπc_int hπcz with ⟨y, hy1, hy2⟩
  exact Set.disjoint_left.mp (hDisj' w hwΛ' hw_ne) hy1 hy2

/-- **Theorem 3b (lattice width $\le 1$, $\Lambda = \mathbb{Z}^n$):**
Let $K \subset \mathbb{R}^n$ be any subset, and suppose there exists a nonzero dual integer vector
$a \in \mathbb{Z}^n \setminus \{0\}$ such that $K$ has width $\le 1$ along $a$, i.e.,
$\langle a, x \rangle - \langle a, y \rangle \le 1$ for all $x, y \in K$. Then `LianXueBoundaryProperty`
holds for $(K, \mathbb{Z}^n)$. -/
theorem lianXue_of_lattice_width_le_one {n : ℕ} {K : Set (Space n)}
    (a : Fin n → ℤ) (ha_ne : a ≠ 0)
    (hWidth : ∀ x ∈ K, ∀ y ∈ K,
      (∑ i : Fin n, (a i : ℝ) * x i) - (∑ i : Fin n, (a i : ℝ) * y i) ≤ 1) :
    LianXueBoundaryProperty (stdZLattice n) K := by
  intro V t hVL _ hVspan hVinK v₀ hv₀
  have hv₀K : t + v₀ ∈ K := hVinK v₀ (subset_convexHull ℝ (V : Set (Space n)) hv₀)
  refine mem_frontier_of_mem_of_not_mem_interior hv₀K ?_
  intro hcInt
  let φ : Space n → ℝ := fun x ↦ ∑ i : Fin n, (a i : ℝ) * x i
  have hex_i : ∃ i : Fin n, a i ≠ 0 := Function.ne_iff.mp ha_ne
  rcases hex_i with ⟨i₀, hai₀⟩
  have h_not_all_zero : ∃ v₁ ∈ V, φ (v₁ - v₀) ≠ 0 := by
    by_contra! h_zero
    let φLin : Space n →ₗ[ℝ] ℝ :=
      { toFun := φ
        map_add' := fun x y ↦ by simp [φ, mul_add, Finset.sum_add_distrib]
        map_smul' := fun r x ↦ by
          simp only [φ, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by ring }
    have hker : Submodule.span ℝ {u : Space n | ∃ v ∈ V, u = v - v₀} ≤ LinearMap.ker φLin := by
      refine Submodule.span_le.mpr ?_
      rintro u ⟨v, hv, rfl⟩
      exact h_zero v hv
    rw [hVspan v₀ hv₀] at hker
    have he_mem : (Pi.single i₀ (1 : ℝ) : Space n) ∈ LinearMap.ker φLin := hker trivial
    have he_val : φ (Pi.single i₀ (1 : ℝ)) = 0 := he_mem
    have ha_real : (a i₀ : ℝ) = 0 := by
      simpa [φ, Pi.single_apply] using he_val
    exact hai₀ (Int.cast_eq_zero.mp ha_real)
  rcases h_not_all_zero with ⟨v₁, hv₁V, hφ_ne⟩
  rcases hVL hv₀ with ⟨z₀, rfl⟩
  rcases hVL hv₁V with ⟨z₁, rfl⟩
  let m : ℤ := ∑ i : Fin n, a i * (z₁ i - z₀ i)
  have hm_cast : (m : ℝ) = φ (intVec z₁ - intVec z₀) := by
    simp [m, φ, intVec, Int.cast_sum, Int.cast_mul, Int.cast_sub]
  have hm_ne : m ≠ 0 := by
    intro hm0
    apply hφ_ne
    rw [← hm_cast, hm0, Int.cast_zero]
  have hm_abs : (1 : ℝ) ≤ |(m : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |m| := Int.one_le_abs hm_ne
    exact_mod_cast h1
  rcases exists_ball_of_mem_interior hcInt with ⟨ε, hε_pos, hBall⟩
  let δ : ℝ := ε / (2 * (|(a i₀ : ℝ)| + 1))
  have hδ_pos : 0 < δ := by positivity
  let stepVec : Space n := Pi.single i₀ (if 0 < (a i₀ : ℝ) * (m : ℝ) then -δ else δ)
  have h_norm : dist (t + intVec z₀ + stepVec) (t + intVec z₀) < ε := by
    rw [dist_eq_norm]
    have hsub : t + intVec z₀ + stepVec - (t + intVec z₀) = stepVec := by abel
    rw [hsub]
    refine ((pi_norm_le_iff_of_nonneg (half_pos hε_pos).le).mpr fun j ↦ ?_).trans_lt
      (half_lt_self hε_pos)
    by_cases hj : j = i₀
    · rw [hj]
      simp only [stepVec, Pi.single_eq_same, Real.norm_eq_abs]
      have habs : |if 0 < (a i₀ : ℝ) * (m : ℝ) then -δ else δ| = δ := by
        split_ifs <;> simp [abs_of_pos hδ_pos]
      rw [habs]
      calc
        ε / (2 * (|(a i₀ : ℝ)| + 1)) ≤ ε / (2 * 1) :=
          div_le_div_of_nonneg_left hε_pos.le (by positivity)
            (by linarith [abs_nonneg (a i₀ : ℝ)])
        _ = ε / 2 := by ring
    · simp [stepVec, Pi.single_eq_of_ne hj, (half_pos hε_pos).le]
  have h_step_in_K : t + intVec z₀ + stepVec ∈ K := hBall _ h_norm
  have hv₁_in_K : t + intVec z₁ ∈ K :=
    hVinK (intVec z₁) (subset_convexHull ℝ (V : Set (Space n)) hv₁V)
  have hai₀_real_ne : (a i₀ : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hai₀
  have hprod_ne : (a i₀ : ℝ) * (m : ℝ) ≠ 0 := mul_ne_zero hai₀_real_ne (Int.cast_ne_zero.mpr hm_ne)
  have h1_base : φ (t + intVec z₁) - φ (t + intVec z₀) = (m : ℝ) := by
    rw [hm_cast]
    simp only [φ, Pi.add_apply, Pi.sub_apply, mul_add, mul_sub, Finset.sum_add_distrib,
      Finset.sum_sub_distrib]
    ring
  have h2_base : φ (t + intVec z₀ + stepVec) = φ (t + intVec z₀) + φ stepVec := by
    simp [φ, mul_add, Finset.sum_add_distrib]
  by_cases hsign : 0 < (a i₀ : ℝ) * (m : ℝ)
  · have hstep_φ : φ stepVec = -(a i₀ : ℝ) * δ := by
      simp [φ, stepVec, hsign, Pi.single_apply]
    by_cases hm_pos : 0 < (m : ℝ)
    · have hai₀_pos : 0 < (a i₀ : ℝ) := (mul_pos_iff_of_pos_right hm_pos).mp hsign
      have hw_bound := hWidth (t + intVec z₁) hv₁_in_K (t + intVec z₀ + stepVec) h_step_in_K
      have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by simpa [abs_of_pos hm_pos] using hm_abs
      have hpos_extra : 0 < (a i₀ : ℝ) * δ := mul_pos hai₀_pos hδ_pos
      linarith
    · have hm_le : (m : ℝ) ≤ 0 := not_lt.mp hm_pos
      have hm_neg : (m : ℝ) < 0 := lt_of_le_of_ne hm_le (Int.cast_ne_zero.mpr hm_ne)
      have hai₀_neg : (a i₀ : ℝ) < 0 := by
        by_contra! hge
        have : (a i₀ : ℝ) * (m : ℝ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hge hm_neg.le
        linarith
      have hw_bound := hWidth (t + intVec z₀ + stepVec) h_step_in_K (t + intVec z₁) hv₁_in_K
      have hm_ge1 : (1 : ℝ) ≤ -(m : ℝ) := by simpa [abs_of_neg hm_neg] using hm_abs
      have hpos_extra : 0 < (-(a i₀ : ℝ)) * δ := mul_pos (neg_pos.mpr hai₀_neg) hδ_pos
      linarith
  · have hsign_lt : (a i₀ : ℝ) * (m : ℝ) < 0 := lt_of_le_of_ne (not_lt.mp hsign) hprod_ne
    have hstep_φ : φ stepVec = (a i₀ : ℝ) * δ := by
      simp [φ, stepVec, hsign, Pi.single_apply]
    by_cases hm_pos : 0 < (m : ℝ)
    · have hai₀_neg : (a i₀ : ℝ) < 0 := by
        by_contra! hge
        have : 0 ≤ (a i₀ : ℝ) * (m : ℝ) := mul_nonneg hge hm_pos.le
        linarith
      have hw_bound := hWidth (t + intVec z₁) hv₁_in_K (t + intVec z₀ + stepVec) h_step_in_K
      have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by simpa [abs_of_pos hm_pos] using hm_abs
      have hpos_extra : 0 < (-(a i₀ : ℝ)) * δ := mul_pos (neg_pos.mpr hai₀_neg) hδ_pos
      linarith
    · have hm_le : (m : ℝ) ≤ 0 := not_lt.mp hm_pos
      have hm_neg : (m : ℝ) < 0 := lt_of_le_of_ne hm_le (Int.cast_ne_zero.mpr hm_ne)
      have hai₀_pos : 0 < (a i₀ : ℝ) := by
        by_contra! hle
        have : 0 ≤ (a i₀ : ℝ) * (m : ℝ) := mul_nonneg_of_nonpos_of_nonpos hle hm_neg.le
        linarith
      have hw_bound := hWidth (t + intVec z₀ + stepVec) h_step_in_K (t + intVec z₁) hv₁_in_K
      have hm_ge1 : (1 : ℝ) ≤ -(m : ℝ) := by simpa [abs_of_neg hm_neg] using hm_abs
      have hpos_extra : 0 < (a i₀ : ℝ) * δ := mul_pos hai₀_pos hδ_pos
      linarith

/-! ### 4. The Lian–Xue Reeve-type bodies have the boundary property (width 1) -/

/-- Lian–Xue's 3D Reeve minimal covering body $\widetilde{T}_m \subset \mathbb{R}^3$
(`arXiv:2606.14584` v3, Theorem 1.2):
$0 \le x_0, x_1 \le 1$ and $\max(0, m(x_0 + x_1 - 1)) \le x_2 \le \min(m x_0, m x_1) + 1$. -/
def reeveBody3D (m : ℕ) : Set (Space 3) :=
  {x : Space 3 | 0 ≤ x 0 ∧ x 0 ≤ 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1 ∧
    0 ≤ x 2 ∧ (m : ℝ) * (x 0 + x 1 - 1) ≤ x 2 ∧
    x 2 ≤ (m : ℝ) * x 0 + 1 ∧ x 2 ≤ (m : ℝ) * x 1 + 1}

/-- **Theorem 4a:** For every $m \in \mathbb{N}$ the body $\widetilde{T}_m$ has the boundary-vertex
property, because it has width $1$ along $e_1$. (Minimality is not used.) -/
theorem reeve3D_satisfies_lianXue (m : ℕ) :
    LianXueBoundaryProperty (stdZLattice 3) (reeveBody3D m) := by
  let a : Fin 3 → ℤ := fun i ↦ if i = 0 then 1 else 0
  have ha_ne : a ≠ 0 := by
    intro h
    have : a 0 = 0 := congr_fun h 0
    simp [a] at this
  refine lianXue_of_lattice_width_le_one a ha_ne ?_
  intro x hx y hy
  have hsum : ∀ p : Space 3, (∑ i : Fin 3, (a i : ℝ) * p i) = p 0 := by
    intro p
    simp [a]
  rw [hsum x, hsum y]
  linarith [hx.2.1, hy.1]

/-- Lian–Xue's 4D centrally symmetric Reeve minimal covering body $\widetilde{T}_m^\bullet \subset \mathbb{R}^4$
(`arXiv:2606.14584` v3, Theorem 1.3):
$\widetilde{T}_m^\bullet = \operatorname{conv}((\widetilde{T}_m \times \{0\}) \cup (-\widetilde{T}_m \times \{1\}))$. -/
def reeveBody4DSym (m : ℕ) : Set (Space 4) :=
  convexHull ℝ
    ({x : Space 4 | (fun i : Fin 3 ↦ x ⟨i.val, by omega⟩) ∈ reeveBody3D m ∧ x 3 = 0} ∪
     {x : Space 4 | (fun i : Fin 3 ↦ -x ⟨i.val, by omega⟩) ∈ reeveBody3D m ∧ x 3 = 1})

/-- **Theorem 4b:** For every $m \in \mathbb{N}$ the body $\widetilde{T}_m^\bullet$ has the
boundary-vertex property, because it has width $1$ along $e_4$. (Minimality is not used.) -/
theorem reeve4DSym_satisfies_lianXue (m : ℕ) :
    LianXueBoundaryProperty (stdZLattice 4) (reeveBody4DSym m) := by
  let a : Fin 4 → ℤ := fun i ↦ if i = 3 then 1 else 0
  have ha_ne : a ≠ 0 := by
    intro h
    have : a 3 = 0 := congr_fun h 3
    simp [a] at this
  have hSlab : reeveBody4DSym m ⊆ {x : Space 4 | 0 ≤ x 3 ∧ x 3 ≤ 1} := by
    refine convexHull_min ?_ ?_
    · rintro x (⟨_, hx3⟩ | ⟨_, hx3⟩)
      · exact ⟨by linarith, by linarith⟩
      · exact ⟨by linarith, by linarith⟩
    · intro x hx y hy α β hα hβ hαβ
      change 0 ≤ α * x 3 + β * y 3 ∧ α * x 3 + β * y 3 ≤ 1
      have hlo : 0 ≤ α * x 3 + β * y 3 := by nlinarith [hx.1, hy.1]
      have hhi : α * x 3 + β * y 3 ≤ α * 1 + β * 1 := by nlinarith [hx.2, hy.2]
      exact ⟨hlo, by linarith⟩
  refine lianXue_of_lattice_width_le_one a ha_ne ?_
  intro x hx y hy
  have hx' := hSlab hx
  have hy' := hSlab hy
  have hsum : ∀ p : Space 4, (∑ i : Fin 4, (a i : ℝ) * p i) = p 3 := by
    intro p
    simp [a]
  rw [hsum x, hsum y]
  linarith [hx'.2, hy'.1]

/-! ### 5. Unit cube with no short lattice vector (core of the parallelotope step) -/

/-- Unit hypercube $[0, 1]^n \subset \mathbb{R}^n$. -/
def unitCube (n : ℕ) : Set (Space n) := {x : Space n | ∀ i : Fin n, 0 ≤ x i ∧ x i ≤ 1}

/-- **Theorem 5:** If $\Lambda \cap (-1, 1)^n \subseteq \{0\}$, then the open cubes
$(0, 1)^n + z$ ($z \in \Lambda$) are pairwise disjoint. Combined with
`lianXue_of_disjoint_interior_translates` this gives the boundary property for $([0,1]^n, \Lambda)$.
(For a minimal covering parallelotope, the hypothesis follows from Codenotti–Freyer–Krivokuća,
`arXiv:2606.14442` Cor. 2.5, eq. (2.8); see also Lian–Xue v3, Lemma 3.7. Prose step, not formalized.) -/
theorem unitCube_disjoint_interior_of_no_short_lattice {n : ℕ} {Λ : Set (Space n)}
    (hNoShort : ∀ z ∈ Λ, z ≠ 0 → ¬ (∀ i : Fin n, -1 < z i ∧ z i < 1)) :
    ∀ z ∈ Λ, z ≠ 0 →
      Disjoint (interior (unitCube n)) ((fun x ↦ x + z) '' interior (unitCube n)) := by
  intro z hzΛ hz_ne
  rw [Set.disjoint_left]
  rintro y hy1 ⟨x, hx1, rfl⟩
  have hSubOpen : interior (unitCube n) ⊆ {p : Space n | ∀ i : Fin n, 0 < p i ∧ p i < 1} := by
    intro p hp i
    rcases exists_ball_of_mem_interior hp with ⟨ε, hε_pos, hBall⟩
    let δ : ℝ := ε / 2
    have hδ_pos : 0 < δ := half_pos hε_pos
    have h_minus : p - Pi.single i δ ∈ unitCube n := by
      apply hBall
      rw [dist_eq_norm]
      have hsub : p - Pi.single i δ - p = -Pi.single i δ := by abel
      rw [hsub, norm_neg]
      refine ((pi_norm_le_iff_of_nonneg hδ_pos.le).mpr fun j ↦ ?_).trans_lt (half_lt_self hε_pos)
      by_cases hj : j = i
      · rw [hj]; simp [Real.norm_eq_abs, abs_of_pos hδ_pos]
      · simp [Pi.single_eq_of_ne hj, hδ_pos.le]
    have h_plus : p + Pi.single i δ ∈ unitCube n := by
      apply hBall
      rw [dist_eq_norm]
      have hsub : p + Pi.single i δ - p = Pi.single i δ := by abel
      rw [hsub]
      refine ((pi_norm_le_iff_of_nonneg hδ_pos.le).mpr fun j ↦ ?_).trans_lt (half_lt_self hε_pos)
      by_cases hj : j = i
      · rw [hj]; simp [Real.norm_eq_abs, abs_of_pos hδ_pos]
      · simp [Pi.single_eq_of_ne hj, hδ_pos.le]
    have h1 := (h_minus i).1
    have h2 := (h_plus i).2
    simp only [Pi.sub_apply, Pi.add_apply, Pi.single_eq_same] at h1 h2
    exact ⟨by linarith, by linarith⟩
  have hx_open := hSubOpen hx1
  have hy_open := hSubOpen hy1
  apply hNoShort z hzΛ hz_ne
  intro i
  specialize hx_open i
  specialize hy_open i
  simp only [Pi.add_apply] at hy_open
  exact ⟨by linarith, by linarith⟩

/-! ### 6. Universal Open-Ray Minimality Certificate & Fáry Triangle Refutation -/

/-- Uniquely-covered locus $U_0(K) = K \setminus \bigcup_{z \in \Lambda \setminus \{0\}} (K + z)$. -/
def uniquelyCoveredLocus {n : ℕ} (Λ K : Set (Space n)) : Set (Space n) :=
  {x ∈ K | ∀ z ∈ Λ, z ≠ 0 → x - z ∉ K}

/-- **Theorem 6a (Soundness of the Open Vertex-Ray Minimality Certificate):**
Let $K = \operatorname{conv}(W)$ cover $\mathbb{R}^n$ by $\Lambda$.
If for every generator $w \in W$ there exist $u \in \mathbb{R}^n$ and $t_{\max} > 0$ such that
$w + t \cdot u \in U_0(K)$ for all $t \in (0, t_{\max}]$, then **no proper compact convex subset**
$K' \subsetneq K$ covers $\mathbb{R}^n$ by $\Lambda$. -/
theorem openRay_minimality_certificate {n : ℕ} {Λ : Set (Space n)}
    {W : Finset (Space n)} {K : Set (Space n)} (hK_eq : K = convexHull ℝ (W : Set (Space n)))
    (hRays : ∀ w ∈ W, ∃ (u : Space n) (t_max : ℝ), 0 < t_max ∧
      ∀ t : ℝ, 0 < t → t ≤ t_max → w + t • u ∈ uniquelyCoveredLocus Λ K) :
    ∀ K' : Set (Space n), IsCompact K' → Convex ℝ K' → K' ⊂ K → ¬ LatticeCovers Λ K' := by
  intro K' hK'_comp hK'_conv hK'_ssub hCov'
  have h_not_all_in : ¬ ((↑W : Set (Space n)) ⊆ K') := by
    intro hSub
    have hK_sub : K ⊆ K' := by
      rw [hK_eq]
      exact convexHull_min hSub hK'_conv
    exact hK'_ssub.2 hK_sub
  rw [Set.not_subset] at h_not_all_in
  rcases h_not_all_in with ⟨w, hwW, hw_not_in⟩
  rcases hRays w hwW with ⟨u, t_max, ht_pos, hRay⟩
  have h_compl_open : IsOpen (K'ᶜ) := hK'_comp.isClosed.isOpen_compl
  have hcont : Continuous (fun t : ℝ ↦ w + t • u) := by fun_prop
  have hev : ∀ᶠ t : ℝ in nhds 0, w + t • u ∈ K'ᶜ :=
    hcont.tendsto 0 |>.eventually (h_compl_open.mem_nhds (by simpa using hw_not_in))
  rcases Metric.eventually_nhds_iff.mp hev with ⟨δ, hδ_pos, hδ⟩
  let t₀ : ℝ := min (δ / 2) t_max
  have ht₀_pos : 0 < t₀ := lt_min (half_pos hδ_pos) ht_pos
  have ht₀_le : t₀ ≤ t_max := min_le_right _ _
  have ht₀_dist : dist t₀ 0 < δ := by
    rw [Real.dist_0_eq_abs, abs_of_pos ht₀_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
  have hp_not_K' : w + t₀ • u ∉ K' := hδ ht₀_dist
  have hp_u0 : w + t₀ • u ∈ uniquelyCoveredLocus Λ K := hRay t₀ ht₀_pos ht₀_le
  rcases hCov' (w + t₀ • u) with ⟨z, hzΛ, hpz⟩
  by_cases hz0 : z = 0
  · subst hz0
    rw [sub_zero] at hpz
    exact hp_not_K' hpz
  · exact hp_u0.2 z hzΛ hz0 (hK'_ssub.1 hpz)

/-- Fáry's 2D covering triangle $T = \{x \in \mathbb{R}^2 : x_0 + x_1 \le 1,\ -2x_0 + x_1 \le 1,\
x_0 - 2x_1 \le 1\} = \operatorname{conv}\{(1,0), (0,1), (-1,-1)\}$. -/
def faryTriangle : Set (Space 2) :=
  {x : Space 2 | x 0 + x 1 ≤ 1 ∧ -2 * x 0 + x 1 ≤ 1 ∧ x 0 - 2 * x 1 ≤ 1}

/-- **Theorem 6b (Fáry negative control):**
1. Fáry's triangle contains $(0,0) \in \operatorname{int}(T)$ together with $(1,0), (0,1) \in T$
   (the vertices of the standard unimodular 2-simplex);
2. Yet shaving the vertex $(1,0)$ to $K' = T \cap \{x_0 \le 3/4\} \subsetneq T$ preserves
   $\mathbb{Z}^2$-covering, proving $T$ is **not** an inclusion-minimal covering body. -/
theorem faryTriangle_not_minimal :
    ((0 : Space 2) ∈ interior faryTriangle) ∧
    (![(1 : ℝ), 0] ∈ faryTriangle ∧ ![(0 : ℝ), 1] ∈ faryTriangle) ∧
    ¬ IsMinimalCoveringBody (stdZLattice 2) faryTriangle := by
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · rw [mem_interior]
    refine ⟨Metric.ball (0 : Space 2) (1 / 4), ?_, Metric.isOpen_ball,
      Metric.mem_ball_self (by norm_num)⟩
    intro y hy
    rw [Metric.mem_ball, dist_zero_right] at hy
    have hy0 : |y 0| < 1 / 4 := by
      have hle : |y 0| ≤ ‖y‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm y 0
      exact hle.trans_lt hy
    have hy1 : |y 1| < 1 / 4 := by
      have hle : |y 1| ≤ ‖y‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm y 1
      exact hle.trans_lt hy
    rcases abs_lt.mp hy0 with ⟨h0l, h0u⟩
    rcases abs_lt.mp hy1 with ⟨h1l, h1u⟩
    exact ⟨by linarith, by linarith, by linarith⟩
  · simp [faryTriangle]
    norm_num
  · simp [faryTriangle]
    norm_num
  · intro hMin
    let K' : Set (Space 2) := faryTriangle ∩ {x : Space 2 | x 0 ≤ 3 / 4}
    have hK'_bdd : Bornology.IsBounded K' := by
      rw [Metric.isBounded_iff_subset_closedBall 0]
      refine ⟨2, fun x hx ↦ ?_⟩
      rcases hx with ⟨⟨h1, h2, h3⟩, h4⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      refine (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)).mpr fun i ↦ ?_
      fin_cases i
      · simp only [Fin.zero_eta, Real.norm_eq_abs, abs_le]
        exact ⟨by linarith, by linarith⟩
      · simp only [Fin.mk_one, Real.norm_eq_abs, abs_le]
        exact ⟨by linarith, by linarith⟩
    have hK'_closed : IsClosed K' := by
      have hc1 : IsClosed {x : Space 2 | x 0 + x 1 ≤ 1} :=
        isClosed_le (by fun_prop) continuous_const
      have hc2 : IsClosed {x : Space 2 | -2 * x 0 + x 1 ≤ 1} :=
        isClosed_le (by fun_prop) continuous_const
      have hc3 : IsClosed {x : Space 2 | x 0 - 2 * x 1 ≤ 1} :=
        isClosed_le (by fun_prop) continuous_const
      have hc4 : IsClosed {x : Space 2 | x 0 ≤ 3 / 4} :=
        isClosed_le (continuous_apply 0) continuous_const
      have hFT : IsClosed faryTriangle := hc1.inter (hc2.inter hc3)
      exact hFT.inter hc4
    have hK'_comp : IsCompact K' := Metric.isCompact_of_isClosed_isBounded hK'_closed hK'_bdd
    have hK'_conv : Convex ℝ K' := by
      refine hMin.1.2.1.inter ?_
      intro x hx y hy a b ha hb hab
      change a * x 0 + b * y 0 ≤ 3 / 4
      have hx0 : x 0 ≤ 3 / 4 := hx
      have hy0 : y 0 ≤ 3 / 4 := hy
      calc
        a * x 0 + b * y 0 ≤ a * (3 / 4) + b * (3 / 4) := by nlinarith
        _ = (a + b) * (3 / 4) := by ring
        _ = 3 / 4 := by rw [hab, one_mul]
    have hK'_ssub : K' ⊂ faryTriangle := by
      refine ⟨Set.inter_subset_left, ?_⟩
      intro hSup
      have hv : ![(1 : ℝ), 0] ∈ K' := hSup (by simp [faryTriangle]; norm_num)
      have hv4 : (![(1 : ℝ), 0] : Space 2) 0 ≤ 3 / 4 := hv.2
      norm_num at hv4
    apply hMin.2.2 K' hK'_comp hK'_conv hK'_ssub
    intro y
    rcases hMin.2.1 y with ⟨z, ⟨z_int, rfl⟩, hyz⟩
    by_cases hle : (y - intVec z_int) 0 ≤ 3 / 4
    · exact ⟨intVec z_int, ⟨z_int, rfl⟩, ⟨hyz, hle⟩⟩
    · have hgt : 3 / 4 < (y - intVec z_int) 0 := not_le.mp hle
      let z' : Fin 2 → ℤ := ![z_int 0 + 1, z_int 1]
      refine ⟨intVec z', ⟨z', rfl⟩, ?_⟩
      rcases hyz with ⟨hf1, hf2, hf3⟩
      have hx0_le1 : (y - intVec z_int) 0 ≤ 1 := by linarith
      have hx1_gt : -1 / 8 < (y - intVec z_int) 1 := by linarith
      have hx1_lt : (y - intVec z_int) 1 < 1 / 4 := by linarith
      have hz0 : (y - intVec z') 0 = (y - intVec z_int) 0 - 1 := by
        simp [intVec, z']
        ring
      have hz1 : (y - intVec z') 1 = (y - intVec z_int) 1 := by
        simp [intVec, z']
      refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
      · rw [hz0, hz1]; linarith
      · rw [hz0, hz1]; linarith
      · rw [hz0, hz1]; linarith
      · change (y - intVec z') 0 ≤ 3 / 4
        rw [hz0]
        linarith

#print axioms lianXueForBody_iff_rootContact_span_ne_top
#print axioms lianXue_of_disjoint_interior_translates
#print axioms lianXue_of_surjective_tile_projection
#print axioms lianXue_of_lattice_width_le_one
#print axioms reeve3D_satisfies_lianXue
#print axioms reeve4DSym_satisfies_lianXue
#print axioms unitCube_disjoint_interior_of_no_short_lattice
#print axioms openRay_minimality_certificate
#print axioms faryTriangle_not_minimal

end X58MinimalCovering
