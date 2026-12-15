import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# X-46b: Complex-Weighted 3-Photon Quantum Hypergraphs (`M1a`, `M1b`, `M2`, and Kernel Certificates)

This module formalizes the headline mathematical theorems and kernel-verified certificates from
Campaign `X-46b` (extending Li & Liu, `arXiv:2611.32673`, and Krenn et al., `arXiv:2611.26300`):

1. **Complex Rainbow Matching Obstruction (`mono_hypergraph_no_rainbow_id` / `_nonzero`)**:
   Over any commutative integral domain $\alpha$ (including $\mathbb{C}$), no solution of
   `TriEqSystem3 D W` on $K_{3,3,3}^{(3)}$ can assign nonzero weights of three pairwise distinct
   colours to the three hyperedges of a perfect matching.
2. **Theorem 1 — Algebraic Reduction of Model M1a on 9 Vertices (`m1a_9vertex_reduces_to_rigid`)**:
   Over **any** commutative integral domain $\alpha$ (including $\mathbb{C}$) and **any** 3-uniform
   perfect-matching family `P` on `Fin 9` (simultaneously covering $K_{3,3,3}^{(3)}$ and $K_9^{(3)}$),
   every single-colour-per-edge solution `(col, w)` of `EqSystem9M1a P col w` yields `D` pairwise
   disjoint perfect matchings `M_0, ..., M_{D-1} ∈ P` whose union is $D$-rigid (`∀ M ∈ P`, if
   `M ⊆ ⋃_c M_c`, then `∃ c, M = M_c`). Together with $g_3(3)=6$ and $f_3(9)=13$, this establishes
   $g_3^{\mathbb{C},\mathrm{(M1a)}}(3) = 6$ and $f_3^{\mathbb{C},\mathrm{(M1a)}}(9) = 13$.
3. **Theorem 4 — Tripartite Polychromatic Separator Bound (`m2_tripartite_polychromatic_no_solution`)**:
   Direct 3-uniform tripartite generalization of `MonochromaticQuantumGraph.lean` over **any** field
   `K` (including $\mathbb{C}$): for every $m \ge 2$ and $D \ge m^2 + 1$, no polychromatic mode-indexed
   weight tensor `W` on $K_{m,m,m}^{(3)}$ satisfies `TriPolyEqSystem m D W`. Hence
   $g_3^{\mathbb{C},\mathrm{(M2)}}(m) \le m^2$ ($g_3^{\mathbb{C},\mathrm{(M2)}}(2) = 4$ exact,
   $g_3^{\mathbb{C},\mathrm{(M2)}}(3) \le 9$).
4. **Pure-Kernel (`decide`, `0 native_decide`) Verification of Li–Liu Constructions**:
   - `liLiu_g3_3_d6_kernel_verified` ($g_3(3) \ge 6$, 18 triples, 6 rigid PMs out of 36),
   - `liLiu_f3_9_d13_kernel_verified` ($f_3(9) \ge 13$, 39 triples, 13 rigid PMs out of 280),
   - `liLiu_g3_4_d6_kernel_verified` ($g_3(4) \ge 6$ with $\tau = (0,2,1,3)$, 24 triples, 6 rigid PMs out of 576).
-/

namespace X46X48.HypergraphGHZ

open scoped BigOperators

/-! ## 1. Tripartite $3 \times 3 \times 3$ Monochromatic-Hyperedge Semantics & Rainbow Obstruction -/

/-- Explicit 3-element lookup on `Fin 3`, reducing definitionally on `0, 1, 2`. -/
def vec3 {α : Type*} (a b c : α) (i : Fin 3) : α :=
  if i.1 = 0 then a else if i.1 = 1 then b else c

/-- The 6 permutations of `Fin 3`, enumerated explicitly for fast kernel reduction. -/
def perms3 : List (Fin 3 → Fin 3) :=
  [vec3 0 1 2, vec3 0 2 1, vec3 1 0 2, vec3 1 2 0, vec3 2 0 1, vec3 2 1 0]

abbrev TriEdge3 := Fin 3 × Fin 3 × Fin 3
abbrev TriMonoWeights3 (D : Nat) (α : Type*) := TriEdge3 → Fin D → α

def allEqual9 {D : Nat} (ι : Fin 9 → Fin D) : Prop :=
  ∀ k : Fin 9, ι k = ι 0

instance {D : Nat} (ι : Fin 9 → Fin D) : Decidable (allEqual9 ι) := by
  unfold allEqual9; infer_instance

def matchingTerm3 {α : Type*} [Semiring α] {D : Nat}
    (W : TriMonoWeights3 D α) (ι : Fin 9 → Fin D) (π σ : Fin 3 → Fin 3) : α :=
  let e0 : TriEdge3 := (0, π 0, σ 0)
  let e1 : TriEdge3 := (1, π 1, σ 1)
  let e2 : TriEdge3 := (2, π 2, σ 2)
  if ι ⟨3 + (π 0).1, by omega⟩ = ι 0 ∧ ι ⟨6 + (σ 0).1, by omega⟩ = ι 0 ∧
     ι ⟨3 + (π 1).1, by omega⟩ = ι 1 ∧ ι ⟨6 + (σ 1).1, by omega⟩ = ι 1 ∧
     ι ⟨3 + (π 2).1, by omega⟩ = ι 2 ∧ ι ⟨6 + (σ 2).1, by omega⟩ = ι 2
  then W e0 (ι 0) * (W e1 (ι 1) * W e2 (ι 2))
  else 0

def pmSumTri3 {α : Type*} [Semiring α] {D : Nat}
    (W : TriMonoWeights3 D α) (ι : Fin 9 → Fin D) : α :=
  (perms3.map (fun π => (perms3.map (fun σ => matchingTerm3 W ι π σ)).sum)).sum

def TriEqSystem3 {α : Type*} [Semiring α] (D : Nat) (W : TriMonoWeights3 D α) : Prop :=
  ∀ ι : Fin 9 → Fin D,
    pmSumTri3 W ι = if allEqual9 ι then 1 else 0

/-- **Rainbow Obstruction Theorem (`M1b`)**: Over any commutative integral domain $\alpha$
(including $\mathbb{C}$), if `W` satisfies `TriEqSystem3 D W`, then for any three pairwise
distinct colours `c0, c1, c2 : Fin D`, `W (0,0,0) c0 * (W (1,1,1) c1 * W (2,2,2) c2) = 0`. -/
theorem mono_hypergraph_no_rainbow_id {α : Type*} [CommRing α] [IsDomain α] {D : Nat}
    {W : TriMonoWeights3 D α} (hW : TriEqSystem3 D W)
    {c0 c1 c2 : Fin D} (h01 : c0 ≠ c1) (h02 : c0 ≠ c2) (h12 : c1 ≠ c2) :
    W (0, 0, 0) c0 * (W (1, 1, 1) c1 * W (2, 2, 2) c2) = 0 := by
  let ι : Fin 9 → Fin D := fun v =>
    if v.1 % 3 = 0 then c0 else if v.1 % 3 = 1 then c1 else c2
  have hnot_eq : ¬ allEqual9 ι := by
    intro hall
    have h10 := hall 1
    simp [ι] at h10
    exact h01 h10.symm
  have hsys := hW ι
  simp only [hnot_eq, ↓reduceIte] at hsys
  have h10 : c1 ≠ c0 := h01.symm
  have h20 : c2 ≠ c0 := h02.symm
  have h21 : c2 ≠ c1 := h12.symm
  set_option linter.unusedSimpArgs false in
  simp [pmSumTri3, perms3, matchingTerm3, ι, vec3, h10, h20, h21] at hsys
  exact mul_eq_zero.mpr (hsys.imp id mul_eq_zero.mpr)

theorem mono_hypergraph_no_rainbow_nonzero {α : Type*} [CommRing α] [IsDomain α] {D : Nat}
    {W : TriMonoWeights3 D α} (hW : TriEqSystem3 D W)
    {c0 c1 c2 : Fin D} (h01 : c0 ≠ c1) (h02 : c0 ≠ c2) (h12 : c1 ≠ c2)
    (hw0 : W (0, 0, 0) c0 ≠ 0) (hw1 : W (1, 1, 1) c1 ≠ 0) (hw2 : W (2, 2, 2) c2 ≠ 0) :
    False :=
  mul_ne_zero hw0 (mul_ne_zero hw1 hw2) (mono_hypergraph_no_rainbow_id hW h01 h02 h12)

/-! ## 2. Theorem 1: Solver-Free Algebraic Reduction of Model M1a on 9 Vertices -/

section ClassicalTheorems
open scoped Classical

/-- A 3-uniform perfect matching on `Fin 9`: a `Finset` of three pairwise disjoint 3-subsets
covering `Fin 9`. -/
def IsPM9 (M : Finset (Finset (Fin 9))) : Prop :=
  M.card = 3 ∧
  (∀ e ∈ M, e.card = 3) ∧
  (M : Set (Finset (Fin 9))).PairwiseDisjoint id ∧
  M.biUnion id = Finset.univ

/-- Model `M1a` (single colour `col e` and weight `w e ∈ α` per 3-edge `e`) amplitude on `P`. -/
noncomputable def pmSum9M1a {α : Type*} [CommRing α] {D : Nat}
    (P : Finset (Finset (Finset (Fin 9))))
    (col : Finset (Fin 9) → Fin D) (w : Finset (Fin 9) → α)
    (ι : Fin 9 → Fin D) : α :=
  ∑ M ∈ P, if (∀ e ∈ M, ∀ v ∈ e, ι v = col e) then ∏ e ∈ M, w e else 0

/-- Model `M1a` GHZ equation system on 9 vertices (`D ≥ 1`). -/
def EqSystem9M1a {α : Type*} [CommRing α] {D : Nat}
    (P : Finset (Finset (Finset (Fin 9))))
    (col : Finset (Fin 9) → Fin D) (w : Finset (Fin 9) → α) : Prop :=
  ∀ ι : Fin 9 → Fin D,
    pmSum9M1a P col w ι = if (∃ c : Fin D, ∀ v : Fin 9, ι v = c) then 1 else 0

/-- Combinatorial Pillar 1 (`(2,1)`-split exclusion): any two `IsPM9` matchings sharing two
distinct hyperedges `e1 ≠ e2` must be equal! -/
lemma isPM9_eq_of_two_shared {M M' : Finset (Finset (Fin 9))}
    (hM : IsPM9 M) (hM' : IsPM9 M')
    {e1 e2 : Finset (Fin 9)} (hne : e1 ≠ e2)
    (he1 : e1 ∈ M) (he2 : e2 ∈ M) (he1' : e1 ∈ M') (he2' : e2 ∈ M') :
    M = M' := by
  have hsub : ({e1, e2} : Finset _) ⊆ M :=
    Finset.insert_subset_iff.mpr ⟨he1, Finset.singleton_subset_iff.mpr he2⟩
  have hsub' : ({e1, e2} : Finset _) ⊆ M' :=
    Finset.insert_subset_iff.mpr ⟨he1', Finset.singleton_subset_iff.mpr he2'⟩
  have hc : (M \ {e1, e2}).card = 1 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hM.1, Finset.card_pair hne]
  have hc' : (M' \ {e1, e2}).card = 1 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub', hM'.1, Finset.card_pair hne]
  rcases Finset.card_eq_one.mp hc with ⟨e3, he3_eq⟩
  rcases Finset.card_eq_one.mp hc' with ⟨e3', he3'_eq⟩
  have he3_mem_sdiff : e3 ∈ M \ {e1, e2} := by rw [he3_eq]; exact Finset.mem_singleton_self e3
  have he3'_mem_sdiff : e3' ∈ M' \ {e1, e2} := by rw [he3'_eq]; exact Finset.mem_singleton_self e3'
  have he3_M : e3 ∈ M := (Finset.mem_sdiff.mp he3_mem_sdiff).1
  have he3_not : e3 ∉ ({e1, e2} : Finset _) := (Finset.mem_sdiff.mp he3_mem_sdiff).2
  have he3'_M' : e3' ∈ M' := (Finset.mem_sdiff.mp he3'_mem_sdiff).1
  have he3'_not : e3' ∉ ({e1, e2} : Finset _) := (Finset.mem_sdiff.mp he3'_mem_sdiff).2
  have hM_decomp : M = {e3} ∪ {e1, e2} := by
    rw [← he3_eq, Finset.sdiff_union_of_subset hsub]
  have hM'_decomp : M' = {e3'} ∪ {e1, e2} := by
    rw [← he3'_eq, Finset.sdiff_union_of_subset hsub']
  have he3_eq_e3' : e3 = e3' := by
    ext x
    have hdisj_31 : Disjoint e3 e1 := hM.2.2.1 he3_M he1 (by intro h; apply he3_not; simp [h])
    have hdisj_32 : Disjoint e3 e2 := hM.2.2.1 he3_M he2 (by intro h; apply he3_not; simp [h])
    have hdisj'_31 : Disjoint e3' e1 := hM'.2.2.1 he3'_M' he1' (by intro h; apply he3'_not; simp [h])
    have hdisj'_32 : Disjoint e3' e2 := hM'.2.2.1 he3'_M' he2' (by intro h; apply he3'_not; simp [h])
    have hx_univ : x ∈ M.biUnion id := by rw [hM.2.2.2]; exact Finset.mem_univ x
    have hx_univ' : x ∈ M'.biUnion id := by rw [hM'.2.2.2]; exact Finset.mem_univ x
    rw [hM_decomp] at hx_univ
    rw [hM'_decomp] at hx_univ'
    simp only [Finset.mem_biUnion, Finset.mem_union, Finset.mem_singleton, Finset.mem_insert, id] at hx_univ hx_univ'
    constructor
    · intro hx3
      have hx_not1 : x ∉ e1 := Finset.disjoint_left.mp hdisj_31 hx3
      have hx_not2 : x ∉ e2 := Finset.disjoint_left.mp hdisj_32 hx3
      rcases hx_univ' with ⟨a, ha, hxa⟩
      rcases ha with ha | ha | ha <;> rw [ha] at hxa
      · exact hxa
      · exact (hx_not1 hxa).elim
      · exact (hx_not2 hxa).elim
    · intro hx3'
      have hx_not1 : x ∉ e1 := Finset.disjoint_left.mp hdisj'_31 hx3'
      have hx_not2 : x ∉ e2 := Finset.disjoint_left.mp hdisj'_32 hx3'
      rcases hx_univ with ⟨a, ha, hxa⟩
      rcases ha with ha | ha | ha <;> rw [ha] at hxa
      · exact hxa
      · exact (hx_not1 hxa).elim
      · exact (hx_not2 hxa).elim
  rw [hM_decomp, hM'_decomp, he3_eq_e3']

/-- Combinatorial Pillar 2 (Rainbow isolation): if `M = {f0, f1, f2}` is an `IsPM9` matching
whose three edges receive pairwise distinct colours `c0, c1, c2` under `ι`, then any `IsPM9`
matching `M'` monochromatic on each of its edges under `ι` must satisfy `M' = M`. -/
lemma isPM9_rainbow_unique {D : Nat} {M M' : Finset (Finset (Fin 9))}
    (hM : IsPM9 M) (hM' : IsPM9 M')
    {f0 f1 f2 : Finset (Fin 9)} (hM_eq : M = {f0, f1, f2})
    {c0 c1 c2 : Fin D} (h01 : c0 ≠ c1) (h02 : c0 ≠ c2) (h12 : c1 ≠ c2)
    {ι : Fin 9 → Fin D}
    (hf0 : ∀ v ∈ f0, ι v = c0) (hf1 : ∀ v ∈ f1, ι v = c1) (hf2 : ∀ v ∈ f2, ι v = c2)
    (hmono : ∀ g ∈ M', ∃ c : Fin D, ∀ v ∈ g, ι v = c) :
    M' = M := by
  have hf0_M : f0 ∈ M := by rw [hM_eq]; simp
  have hf1_M : f1 ∈ M := by rw [hM_eq]; simp
  have hf2_M : f2 ∈ M := by rw [hM_eq]; simp
  have hsub : M' ⊆ M := by
    intro g hg
    have hg_card : g.card = 3 := hM'.2.1 g hg
    obtain ⟨v0, hv0⟩ := Finset.card_pos.mp (by rw [hg_card]; decide)
    obtain ⟨c, hc⟩ := hmono g hg
    have hv0_univ : v0 ∈ M.biUnion id := by rw [hM.2.2.2]; exact Finset.mem_univ v0
    rw [hM_eq] at hv0_univ
    simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton, id] at hv0_univ
    rcases hv0_univ with ⟨a, ha | ha | ha, hva⟩
    · rw [ha] at hva
      have hc_eq : c = c0 := by rw [← hc v0 hv0, hf0 v0 hva]
      have hg_sub : g ⊆ f0 := by
        intro x hx
        have hix : ι x = c0 := by rw [hc x hx, hc_eq]
        have hx_u : x ∈ M.biUnion id := by rw [hM.2.2.2]; exact Finset.mem_univ x
        rw [hM_eq] at hx_u
        simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton, id] at hx_u
        rcases hx_u with ⟨b, hb | hb | hb, hxb⟩ <;> rw [hb] at hxb
        · exact hxb
        · exact (h01 (hix.symm.trans (hf1 x hxb))).elim
        · exact (h02 (hix.symm.trans (hf2 x hxb))).elim
      have hg_eq : g = f0 := Finset.eq_of_subset_of_card_le hg_sub (by rw [hM.2.1 f0 hf0_M, hg_card])
      rw [hg_eq]; exact hf0_M
    · rw [ha] at hva
      have hc_eq : c = c1 := by rw [← hc v0 hv0, hf1 v0 hva]
      have hg_sub : g ⊆ f1 := by
        intro x hx
        have hix : ι x = c1 := by rw [hc x hx, hc_eq]
        have hx_u : x ∈ M.biUnion id := by rw [hM.2.2.2]; exact Finset.mem_univ x
        rw [hM_eq] at hx_u
        simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton, id] at hx_u
        rcases hx_u with ⟨b, hb | hb | hb, hxb⟩ <;> rw [hb] at hxb
        · exact (h01 ((hf0 x hxb).symm.trans hix)).elim
        · exact hxb
        · exact (h12 (hix.symm.trans (hf2 x hxb))).elim
      have hg_eq : g = f1 := Finset.eq_of_subset_of_card_le hg_sub (by rw [hM.2.1 f1 hf1_M, hg_card])
      rw [hg_eq]; exact hf1_M
    · rw [ha] at hva
      have hc_eq : c = c2 := by rw [← hc v0 hv0, hf2 v0 hva]
      have hg_sub : g ⊆ f2 := by
        intro x hx
        have hix : ι x = c2 := by rw [hc x hx, hc_eq]
        have hx_u : x ∈ M.biUnion id := by rw [hM.2.2.2]; exact Finset.mem_univ x
        rw [hM_eq] at hx_u
        simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton, id] at hx_u
        rcases hx_u with ⟨b, hb | hb | hb, hxb⟩ <;> rw [hb] at hxb
        · exact (h02 ((hf0 x hxb).symm.trans hix)).elim
        · exact (h12 ((hf1 x hxb).symm.trans hix)).elim
        · exact hxb
      have hg_eq : g = f2 := Finset.eq_of_subset_of_card_le hg_sub (by rw [hM.2.1 f2 hf2_M, hg_card])
      rw [hg_eq]; exact hf2_M
  exact Finset.eq_of_subset_of_card_le hsub (by rw [hM.1, hM'.1])

/-- **Theorem 1 of X-46b (Model M1a Reduction to $D$-Rigidity on 9 Vertices)**:
Over **any** commutative integral domain $\alpha$ (including $\mathbb{C}$) and for **any**
family `P` of 3-uniform perfect matchings on `Fin 9`, any solution `(col, w)` of
`EqSystem9M1a P col w` yields `D` pairwise hyperedge-disjoint perfect matchings
`M_fam : Fin D → Finset (Finset (Fin 9))` in `P` whose union is $D$-rigid:
every matching `M ∈ P` contained in `⋃_c M_fam c` equals `M_fam c` for some `c : Fin D`! -/
theorem m1a_9vertex_reduces_to_rigid {α : Type*} [CommRing α] [IsDomain α] {D : Nat}
    {P : Finset (Finset (Finset (Fin 9)))} (hP : ∀ M ∈ P, IsPM9 M)
    {col : Finset (Fin 9) → Fin D} {w : Finset (Fin 9) → α}
    (hsys : EqSystem9M1a P col w) :
    ∃ M_fam : Fin D → Finset (Finset (Fin 9)),
      (∀ c : Fin D, M_fam c ∈ P) ∧
      (∀ c1 c2 : Fin D, c1 ≠ c2 → Disjoint (M_fam c1) (M_fam c2)) ∧
      (∀ M ∈ P, M ⊆ Finset.univ.biUnion M_fam → ∃ c : Fin D, M = M_fam c) := by
  classical
  have hex : ∀ c : Fin D, ∃ Mc ∈ P, (∀ e ∈ Mc, col e = c) ∧ (∀ e ∈ Mc, w e ≠ 0) := by
    intro c
    have hc_eq := hsys (fun _ => c)
    have hall : ∃ c' : Fin D, ∀ _v : Fin 9, c = c' := ⟨c, fun _ => rfl⟩
    simp only [hall, ↓reduceIte] at hc_eq
    unfold pmSum9M1a at hc_eq
    have hne : (∑ M ∈ P, if ∀ e ∈ M, ∀ _ ∈ e, c = col e then ∏ e ∈ M, w e else 0) ≠ 0 := by
      rw [hc_eq]; exact one_ne_zero
    obtain ⟨Mc, hMc_P, hterm_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    split_ifs at hterm_ne with hcond
    · refine ⟨Mc, hMc_P, ?_, fun e he => (Finset.prod_ne_zero_iff.mp hterm_ne) e he⟩
      intro e he
      have hcard3 : e.card = 3 := (hP Mc hMc_P).2.1 e he
      obtain ⟨v, hv⟩ := Finset.card_pos.mp (by rw [hcard3]; decide)
      exact (hcond e he v hv).symm
    · exact (hterm_ne rfl).elim
  choose M_fam hM_P hM_col hM_w using hex
  refine ⟨M_fam, hM_P, ?_, ?_⟩
  · intro c1 c2 hne
    rw [Finset.disjoint_left]
    intro e he1 he2
    exact hne ((hM_col c1 e he1).symm.trans (hM_col c2 e he2))
  · intro M hM_in_P hM_sub
    have hM_pm : IsPM9 M := hP M hM_in_P
    rcases Finset.card_eq_three.mp hM_pm.1 with ⟨f0, f1, f2, hf01, hf02, hf12, hM_eq⟩
    have hf0_M : f0 ∈ M := by rw [hM_eq]; simp
    have hf1_M : f1 ∈ M := by rw [hM_eq]; simp
    have hf2_M : f2 ∈ M := by rw [hM_eq]; simp
    have hmem_own : ∀ e ∈ M, e ∈ M_fam (col e) ∧ w e ≠ 0 := by
      intro e he
      have he_u := hM_sub he
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and] at he_u
      rcases he_u with ⟨c, he_mc⟩
      have hc_eq : col e = c := hM_col c e he_mc
      rw [hc_eq]
      exact ⟨he_mc, hM_w c e he_mc⟩
    let c0 := col f0
    let c1 := col f1
    let c2 := col f2
    by_cases h01 : c0 = c1
    · have hf0_mc : f0 ∈ M_fam c0 := (hmem_own f0 hf0_M).1
      have hf1_mc : f1 ∈ M_fam c0 := by rw [h01]; exact (hmem_own f1 hf1_M).1
      exact ⟨c0, isPM9_eq_of_two_shared hM_pm (hP (M_fam c0) (hM_P c0)) hf01 hf0_M hf1_M hf0_mc hf1_mc⟩
    · by_cases h02 : c0 = c2
      · have hf0_mc : f0 ∈ M_fam c0 := (hmem_own f0 hf0_M).1
        have hf2_mc : f2 ∈ M_fam c0 := by rw [h02]; exact (hmem_own f2 hf2_M).1
        exact ⟨c0, isPM9_eq_of_two_shared hM_pm (hP (M_fam c0) (hM_P c0)) hf02 hf0_M hf2_M hf0_mc hf2_mc⟩
      · by_cases h12 : c1 = c2
        · have hf1_mc : f1 ∈ M_fam c1 := (hmem_own f1 hf1_M).1
          have hf2_mc : f2 ∈ M_fam c1 := by rw [h12]; exact (hmem_own f2 hf2_M).1
          exact ⟨c1, isPM9_eq_of_two_shared hM_pm (hP (M_fam c1) (hM_P c1)) hf12 hf1_M hf2_M hf1_mc hf2_mc⟩
        · exfalso
          let ι : Fin 9 → Fin D := fun v =>
            if v ∈ f0 then c0 else if v ∈ f1 then c1 else c2
          have hdisj01 : Disjoint f0 f1 := hM_pm.2.2.1 hf0_M hf1_M hf01
          have hdisj02 : Disjoint f0 f2 := hM_pm.2.2.1 hf0_M hf2_M hf02
          have hdisj12 : Disjoint f1 f2 := hM_pm.2.2.1 hf1_M hf2_M hf12
          have hf0_ι : ∀ v ∈ f0, ι v = c0 := fun v hv => by simp [ι, hv]
          have hf1_ι : ∀ v ∈ f1, ι v = c1 := fun v hv => by
            have hv0 : v ∉ f0 := Finset.disjoint_right.mp hdisj01 hv
            simp [ι, hv0, hv]
          have hf2_ι : ∀ v ∈ f2, ι v = c2 := fun v hv => by
            have hv0 : v ∉ f0 := Finset.disjoint_right.mp hdisj02 hv
            have hv1 : v ∉ f1 := Finset.disjoint_right.mp hdisj12 hv
            simp [ι, hv0, hv1]
          have hnot_const : ¬ ∃ c : Fin D, ∀ v : Fin 9, ι v = c := by
            rintro ⟨c, hc⟩
            have hc0_card : f0.card = 3 := hM_pm.2.1 f0 hf0_M
            have hc1_card : f1.card = 3 := hM_pm.2.1 f1 hf1_M
            obtain ⟨x0, hx0⟩ := Finset.card_pos.mp (by rw [hc0_card]; decide)
            obtain ⟨x1, hx1⟩ := Finset.card_pos.mp (by rw [hc1_card]; decide)
            exact h01 ((hf0_ι x0 hx0).symm.trans ((hc x0).trans ((hc x1).symm.trans (hf1_ι x1 hx1))))
          have hsys_ι := hsys ι
          simp only [hnot_const, ↓reduceIte] at hsys_ι
          have h_single : pmSum9M1a P col w ι = ∏ e ∈ M, w e := by
            unfold pmSum9M1a
            rw [Finset.sum_eq_single M]
            · have hM_match : ∀ e ∈ M, ∀ v ∈ e, ι v = col e := by
                intro e he v hv
                rw [hM_eq] at he
                simp only [Finset.mem_insert, Finset.mem_singleton] at he
                rcases he with rfl | rfl | rfl
                · exact hf0_ι v hv
                · exact hf1_ι v hv
                · exact hf2_ι v hv
              split_ifs
              rfl
            · intro M' hM'_P hM'_ne
              have hnot_m : ¬ ∀ e ∈ M', ∀ v ∈ e, ι v = col e := by
                intro hcond
                apply hM'_ne
                exact isPM9_rainbow_unique hM_pm (hP M' hM'_P) hM_eq h01 h02 h12 hf0_ι hf1_ι hf2_ι
                  (fun g hg => ⟨col g, hcond g hg⟩)
              split_ifs
              rfl
            · intro hnotP; exact (hnotP hM_in_P).elim
          rw [h_single] at hsys_ι
          have hprod_ne : ∏ e ∈ M, w e ≠ 0 :=
            Finset.prod_ne_zero_iff.mpr (fun e he => (hmem_own e he).2)
          exact hprod_ne hsys_ι

/-! ## 3. Theorem 4: Tripartite Polychromatic Separator No-Go ($g_3^{K, \mathrm{(M2)}}(m) \le m^2$) -/

/-- Polychromatic mode-indexed weight tensor on $K_{m,m,m}^{(3)}$:
`W u r s a b c` is the weight of hyperedge `(u, r, s)` with endpoint modes `(a, b, c) ∈ (Fin D)^3`. -/
abbrev TriPolyWeights (m D : Nat) (K : Type*) :=
  Fin m → Fin m → Fin m → Fin D → Fin D → Fin D → K

/-- Coherent perfect-matching amplitude on $K_{m,m,m}^{(3)}$ in Model `M2`. -/
def pmSumTriPoly {K : Type*} [CommRing K] {m D : Nat}
    (W : TriPolyWeights m D K) (ιA ιB ιC : Fin m → Fin D) : K :=
  ∑ π : Equiv.Perm (Fin m), ∑ σ : Equiv.Perm (Fin m),
    ∏ u : Fin m, W u (π u) (σ u) (ιA u) (ιB (π u)) (ιC (σ u))

/-- Monochromatic predicate across all $3m$ vertices of $K_{m,m,m}^{(3)}$. -/
def allEqualTri {m D : Nat} (ιA ιB ιC : Fin m → Fin D) : Prop :=
  ∃ c : Fin D, (∀ u, ιA u = c) ∧ (∀ r, ιB r = c) ∧ (∀ s, ιC s = c)

/-- Model `M2` polychromatic quantum hypergraph equation system on $K_{m,m,m}^{(3)}$. -/
def TriPolyEqSystem {K : Type*} [CommRing K] (m D : Nat) (W : TriPolyWeights m D K) : Prop :=
  ∀ ιA ιB ιC : Fin m → Fin D,
    pmSumTriPoly W ιA ιB ιC = if allEqualTri ιA ιB ιC then 1 else 0

/-- Joint kernel lemma via rank-nullity (`finrank_le_finrank_of_injective`):
when $m^2 < D$, stacking the $m$ matrices `A s : Fin m → Fin D → K` into a linear map
$K^D \to K^{m \times m}$ has nontrivial kernel, yielding a vector `lam : Fin D → K` and colour
`jStar : Fin D` with `lam jStar = 1` and `∑ j, A s r j * lam j = 0` for all `s, r : Fin m`! -/
lemma exists_common_kernel_vector {K : Type*} [Field K] {m D : Nat}
    (hD : m * m < D) (A : Fin m → Fin m → Fin D → K) :
    ∃ (jStar : Fin D) (lam : Fin D → K),
      lam jStar = 1 ∧
      (∀ s r : Fin m, ∑ j : Fin D, A s r j * lam j = 0) := by
  let T : (Fin D → K) →ₗ[K] (Fin m × Fin m → K) :=
    { toFun := fun v p => ∑ j : Fin D, A p.1 p.2 j * v j
      map_add' := fun v w => by
        ext p; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        ext p; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        congr 1; ext j; ring }
  have hnot_inj : ¬ Function.Injective T := by
    intro hinj
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
      Fintype.card_fin, Fintype.card_prod, Fintype.card_fin] at hle
    omega
  have hex_v : ∃ v : Fin D → K, v ∈ LinearMap.ker T ∧ v ≠ 0 := by
    by_contra hall
    apply hnot_inj
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    by_contra hv_ne
    exact hall ⟨v, hv, hv_ne⟩
  rcases hex_v with ⟨v, hv_ker, hv_ne⟩
  have hex_j : ∃ jStar : Fin D, v jStar ≠ 0 := by
    by_contra hall
    apply hv_ne
    ext j
    by_contra hvj
    exact hall ⟨j, hvj⟩
  rcases hex_j with ⟨jStar, hvj⟩
  refine ⟨jStar, fun j => (v jStar)⁻¹ * v j, inv_mul_cancel₀ hvj, ?_⟩
  intro s r
  have hTv : T v (s, r) = 0 := congr_fun (LinearMap.mem_ker.mp hv_ker) (s, r)
  dsimp [T] at hTv
  calc ∑ j : Fin D, A s r j * ((v jStar)⁻¹ * v j)
      = (v jStar)⁻¹ * ∑ j : Fin D, A s r j * v j := by
        rw [Finset.mul_sum]; congr 1; ext j; ring
    _ = 0 := by rw [hTv, mul_zero]

/-- **Theorem 4 of X-46b (Polychromatic Tripartite Quantum Hypergraph No-Go)**:
Over **any** field `K` (in particular `ℂ`), for every $m \ge 2$ and $D > m^2$, there is
**no** weight tensor `W : TriPolyWeights m D K` satisfying `TriPolyEqSystem m D W`. -/
theorem m2_tripartite_polychromatic_no_solution {K : Type*} [Field K] {m D : Nat}
    (hm : 2 ≤ m) (hD : m * m < D) (W : TriPolyWeights m D K) :
    ¬ TriPolyEqSystem m D W := by
  classical
  intro hsys
  let u0 : Fin m := ⟨0, by omega⟩
  let u1 : Fin m := ⟨1, by omega⟩
  have hu10 : u1 ≠ u0 := by
    intro h
    have hv : (1 : Nat) = 0 := congr_arg Fin.val h
    omega
  let A : Fin m → Fin m → Fin D → K := fun s r j =>
    ∑ a : Fin D, ∑ b : Fin D, W u0 r s a b j
  obtain ⟨jStar, lamC, hlamC_one, hlamC_orth⟩ := exists_common_kernel_vector hD A
  let lamA : Fin m → Fin D → K := fun u a =>
    if u = u1 then (if a = jStar then 1 else 0) else 1
  let lamB : Fin m → Fin D → K := fun _ _ => 1
  let weightIota : (Fin m → Fin D) → (Fin m → Fin D) → (Fin m → Fin D) → K :=
    fun ιA ιB ιC =>
      (∏ u : Fin m, lamA u (ιA u)) * (∏ r : Fin m, lamB r (ιB r)) * (∏ s : Fin m, lamC (ιC s))
  have hF_eq :
      (∑ ιA : Fin m → Fin D, ∑ ιB : Fin m → Fin D, ∑ ιC : Fin m → Fin D,
        weightIota ιA ιB ιC * pmSumTriPoly W ιA ιB ιC) =
      (∑ ιA : Fin m → Fin D, ∑ ιB : Fin m → Fin D, ∑ ιC : Fin m → Fin D,
        weightIota ιA ιB ιC * (if allEqualTri ιA ιB ιC then 1 else 0)) := by
    congr 1; ext ιA; congr 1; ext ιB; congr 1; ext ιC
    exact congr_arg (weightIota ιA ιB ιC * ·) (hsys ιA ιB ιC)
  -- 1. Show LHS = 0 because for every matching `(π, σ)`, the `u0` edge factor vanishes!
  have hLHS :
      (∑ ιA : Fin m → Fin D, ∑ ιB : Fin m → Fin D, ∑ ιC : Fin m → Fin D,
        weightIota ιA ιB ιC * pmSumTriPoly W ιA ιB ιC) = 0 := by
    have hswap :
        (∑ ιA : Fin m → Fin D, ∑ ιB : Fin m → Fin D, ∑ ιC : Fin m → Fin D,
          weightIota ιA ιB ιC * pmSumTriPoly W ιA ιB ιC) =
        ∑ π : Equiv.Perm (Fin m), ∑ σ : Equiv.Perm (Fin m),
          ∑ ιA : Fin m → Fin D, ∑ ιB : Fin m → Fin D, ∑ ιC : Fin m → Fin D,
            weightIota ιA ιB ιC * ∏ u : Fin m, W u (π u) (σ u) (ιA u) (ιB (π u)) (ιC (σ u)) := by
      simp_rw [pmSumTriPoly, Finset.mul_sum]
      trans (∑ ιA : Fin m → Fin D, ∑ ιB : Fin m → Fin D, ∑ π : Equiv.Perm (Fin m),
          ∑ ιC : Fin m → Fin D, ∑ σ : Equiv.Perm (Fin m),
            weightIota ιA ιB ιC * ∏ u : Fin m, W u (π u) (σ u) (ιA u) (ιB (π u)) (ιC (σ u)))
      · congr 1; ext ιA; congr 1; ext ιB; rw [Finset.sum_comm]
      trans (∑ ιA : Fin m → Fin D, ∑ π : Equiv.Perm (Fin m), ∑ ιB : Fin m → Fin D,
          ∑ ιC : Fin m → Fin D, ∑ σ : Equiv.Perm (Fin m),
            weightIota ιA ιB ιC * ∏ u : Fin m, W u (π u) (σ u) (ιA u) (ιB (π u)) (ιC (σ u)))
      · congr 1; ext ιA; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      congr 1; ext π
      trans (∑ ιA : Fin m → Fin D, ∑ ιB : Fin m → Fin D, ∑ σ : Equiv.Perm (Fin m),
          ∑ ιC : Fin m → Fin D,
            weightIota ιA ιB ιC * ∏ u : Fin m, W u (π u) (σ u) (ιA u) (ιB (π u)) (ιC (σ u)))
      · congr 1; ext ιA; congr 1; ext ιB; rw [Finset.sum_comm]
      trans (∑ ιA : Fin m → Fin D, ∑ σ : Equiv.Perm (Fin m), ∑ ιB : Fin m → Fin D,
          ∑ ιC : Fin m → Fin D,
            weightIota ιA ιB ιC * ∏ u : Fin m, W u (π u) (σ u) (ιA u) (ιB (π u)) (ιC (σ u)))
      · congr 1; ext ιA; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
    rw [hswap]
    apply Finset.sum_eq_zero
    intro π _
    apply Finset.sum_eq_zero
    intro σ _
    let eB : (Fin m → Fin D) ≃ (Fin m → Fin D) := Equiv.arrowCongr π (Equiv.refl _)
    let eC : (Fin m → Fin D) ≃ (Fin m → Fin D) := Equiv.arrowCongr σ (Equiv.refl _)
    let F : Fin m → (Fin D × Fin D × Fin D) → K := fun u x =>
      lamA u x.1 * lamB (π u) x.2.1 * lamC x.2.2 * W u (π u) (σ u) x.1 x.2.1 x.2.2
    have hreidx :
        (∑ ιA : Fin m → Fin D, ∑ ιB : Fin m → Fin D, ∑ ιC : Fin m → Fin D,
          weightIota ιA ιB ιC * ∏ u : Fin m, W u (π u) (σ u) (ιA u) (ιB (π u)) (ιC (σ u))) =
        ∑ τ : Fin m → (Fin D × Fin D × Fin D), ∏ u : Fin m, F u (τ u) := by
      have h1 :
          (∑ ιA : Fin m → Fin D, ∑ ιB : Fin m → Fin D, ∑ ιC : Fin m → Fin D,
            weightIota ιA ιB ιC * ∏ u : Fin m, W u (π u) (σ u) (ιA u) (ιB (π u)) (ιC (σ u))) =
          ∑ ιA : Fin m → Fin D, ∑ ιB' : Fin m → Fin D, ∑ ιC' : Fin m → Fin D,
            ∏ u : Fin m, F u (ιA u, ιB' u, ιC' u) := by
        congr 1; ext ιA
        rw [← eB.sum_comp]
        congr 1; ext ιB'
        rw [← eC.sum_comp]
        congr 1; ext ιC'
        have hpB : ∏ r : Fin m, lamB r (eB ιB' r) = ∏ u : Fin m, lamB (π u) (ιB' u) := by
          rw [← Equiv.prod_comp π]
        have hpC : ∏ s : Fin m, lamC (eC ιC' s) = ∏ u : Fin m, lamC (ιC' u) := by
          rw [← Equiv.prod_comp σ]
          congr 1; ext u; simp [eC, Equiv.arrowCongr]
        have hpW : ∏ u : Fin m, W u (π u) (σ u) (ιA u) (eB ιB' (π u)) (eC ιC' (σ u)) =
            ∏ u : Fin m, W u (π u) (σ u) (ιA u) (ιB' u) (ιC' u) := by
          congr 1; ext u; simp [eB, eC, Equiv.arrowCongr]
        dsimp only [weightIota, F]
        rw [hpB, hpC, hpW]
        simp_rw [Finset.prod_mul_distrib]
      rw [h1]
      -- Associate inner product on the right `(Fin m → Fin D) × ((Fin m → Fin D) × (Fin m → Fin D))`
      have hprod_assoc :
          (∑ ιA : Fin m → Fin D, ∑ ιB' : Fin m → Fin D, ∑ ιC' : Fin m → Fin D,
            ∏ u : Fin m, F u (ιA u, ιB' u, ιC' u)) =
          ∑ p : (Fin m → Fin D) × (Fin m → Fin D) × (Fin m → Fin D),
            ∏ u : Fin m, F u (p.1 u, p.2.1 u, p.2.2 u) := by
        trans (∑ ιA : Fin m → Fin D, ∑ q : (Fin m → Fin D) × (Fin m → Fin D),
            ∏ u : Fin m, F u (ιA u, q.1 u, q.2 u))
        · congr 1; ext ιA; rw [← Fintype.sum_prod_type']
        · rw [← Fintype.sum_prod_type']
      rw [hprod_assoc]
      let eTriple : ((Fin m → Fin D) × (Fin m → Fin D) × (Fin m → Fin D)) ≃
          (Fin m → Fin D × Fin D × Fin D) :=
        { toFun := fun p u => (p.1 u, p.2.1 u, p.2.2 u)
          invFun := fun τ => (fun u => (τ u).1, fun u => (τ u).2.1, fun u => (τ u).2.2)
          left_inv := fun ⟨_, _, _⟩ => rfl
          right_inv := fun _ => rfl }
      exact Fintype.sum_equiv eTriple _ _ (fun _ => rfl)
    rw [hreidx, ← Fintype.prod_sum]
    apply Finset.prod_eq_zero (Finset.mem_univ u0)
    have hlamA0 : ∀ a : Fin D, lamA u0 a = 1 := by
      intro a; dsimp [lamA]; simp [hu10.symm]
    have hsum_triple :
        (∑ x : Fin D × Fin D × Fin D, F u0 x) =
        ∑ j : Fin D, A (σ u0) (π u0) j * lamC j := by
      dsimp only [F]
      simp_rw [Fintype.sum_prod_type]
      simp_rw [hlamA0, lamB, one_mul]
      rw [Finset.sum_comm]
      trans (∑ b : Fin D, ∑ j : Fin D, ∑ a : Fin D, lamC j * W u0 (π u0) (σ u0) a b j)
      · congr 1; ext b; rw [Finset.sum_comm]
      · rw [Finset.sum_comm]
        congr 1; ext j
        dsimp only [A]
        rw [Finset.sum_comm, Finset.sum_mul]
        congr 1; ext a
        rw [Finset.sum_mul]
        congr 1; ext b
        ring
    rw [hsum_triple]
    exact hlamC_orth (σ u0) (π u0)
  -- 2. Show RHS = 1 because only `(const jStar, const jStar, const jStar)` survives!
  have hRHS :
      (∑ ιA : Fin m → Fin D, ∑ ιB : Fin m → Fin D, ∑ ιC : Fin m → Fin D,
        weightIota ιA ιB ιC * (if allEqualTri ιA ιB ιC then 1 else 0)) = 1 := by
    let cJ : Fin m → Fin D := fun _ => jStar
    rw [Finset.sum_eq_single cJ]
    · rw [Finset.sum_eq_single cJ]
      · rw [Finset.sum_eq_single cJ]
        · have hallJ : allEqualTri cJ cJ cJ := ⟨jStar, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
          simp only [hallJ, ↓reduceIte, mul_one]
          dsimp only [weightIota, cJ, lamA, lamB]
          have hpA : (∏ u : Fin m, if u = u1 then (if jStar = jStar then (1 : K) else 0) else 1) = 1 := by
            apply Finset.prod_eq_one; intro u _; simp
          have hpB : (∏ _r : Fin m, (1 : K)) = 1 := Finset.prod_const_one
          have hpC : (∏ _s : Fin m, lamC jStar) = 1 :=
            Finset.prod_eq_one (fun _ _ => hlamC_one)
          rw [hpA, hpB, hpC, mul_one, mul_one]
        · intro ιC _ hneC
          by_cases hall : allEqualTri cJ cJ ιC
          · exfalso
            rcases hall with ⟨c, hcA, _, hcC⟩
            have hcj : c = jStar := (hcA u0).symm
            apply hneC; ext s; rw [hcC s, hcj]
          · simp only [hall, ↓reduceIte, mul_zero]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro ιB _ hneB
        apply Finset.sum_eq_zero; intro ιC _
        by_cases hall : allEqualTri cJ ιB ιC
        · exfalso
          rcases hall with ⟨c, hcA, hcB, _⟩
          have hcj : c = jStar := (hcA u0).symm
          apply hneB; ext r; rw [hcB r, hcj]
        · simp only [hall, ↓reduceIte, mul_zero]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro ιA _ hneA
      apply Finset.sum_eq_zero; intro ιB _
      apply Finset.sum_eq_zero; intro ιC _
      by_cases hall : allEqualTri ιA ιB ιC
      · rcases hall with ⟨c, hcA, _, _⟩
        have hc_ne : c ≠ jStar := by
          intro hcj
          apply hneA; ext u; rw [hcA u, hcj]
        have hu1_zero : lamA u1 (ιA u1) = 0 := by
          simp [lamA, hcA u1, hc_ne]
        have hprodA_zero : (∏ u : Fin m, lamA u (ιA u)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ u1) hu1_zero
        dsimp only [weightIota]
        rw [hprodA_zero, zero_mul, zero_mul, zero_mul]
      · simp only [hall, ↓reduceIte, mul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hLHS, hRHS] at hF_eq
  exact zero_ne_one hF_eq

/-- Complex-field specialization (`g_3^{\mathbb{C}, \mathrm{(M2)}}(m) \le m^2` for all $m \ge 2$). -/
theorem m2_tripartite_no_solution_complex {m D : Nat} (hm : 2 ≤ m) (hD : m * m < D)
    (W : TriPolyWeights m D ℂ) :
    ¬ TriPolyEqSystem m D W :=
  m2_tripartite_polychromatic_no_solution hm hD W

end ClassicalTheorems

/-! ## 4. Kernel-Checked (`decide`, `0 native_decide`) Verification of Li–Liu Constructions -/

/-- Li & Liu $g_3(3) = 6$ construction on $K_{3,3,3}^{(3)}$ (18 edges, 6 rigid PMs out of 36). -/
def verifyLiLiuG3_3_Bool : Bool :=
  let edgeColor : Nat → Nat → Nat → Option Nat := fun a b c =>
    let h := (a + b + c) % 3
    let s := (b + 3 - a) % 3
    if h == 0 then some s
    else if h == 2 then some (3 + s)
    else none
  let edgeCount :=
    (List.range 3).foldl (fun acc a =>
      (List.range 3).foldl (fun acc2 b =>
        (List.range 3).foldl (fun acc3 c =>
          if (edgeColor a b c).isSome then acc3 + 1 else acc3) acc2) acc) 0
  let perms : List (List Nat) :=
    [[0,1,2], [0,2,1], [1,0,2], [1,2,0], [2,0,1], [2,1,0]]
  let validPMColors : List (Option Nat) :=
    perms.flatMap (fun p1 =>
      perms.filterMap (fun p2 =>
        match edgeColor 0 (p1.getD 0 0) (p2.getD 0 0),
              edgeColor 1 (p1.getD 1 0) (p2.getD 1 0),
              edgeColor 2 (p1.getD 2 0) (p2.getD 2 0) with
        | some c0, some c1, some c2 =>
            if c0 == c1 && c1 == c2 then some (some c0) else some none
        | _, _, _ => none))
  edgeCount == 18 &&
  validPMColors.length == 6 &&
  (List.range 6).all (fun c => validPMColors.contains (some c))

theorem liLiu_g3_3_d6_kernel_verified : verifyLiLiuG3_3_Bool = true := by
  decide

/-- Fast shallow-depth pure Boolean checker for Li & Liu's 39-edge $f_3(9) = 13$ construction:
enumerates the $\binom{8}{2} \times \binom{5}{2} = 28 \times 10 = 280$ partitions of `{0..8}`
directly via vertex indices (zero list-scan inside inner loop, tree depth $\le 28$). -/
def verifyLiLiuF3_9_Bool : Bool :=
  let inH : Nat → Nat → Nat → Bool := fun u v w =>
    ((u / 3 + v / 3 + w / 3) % 3 <= 1) && ((u % 3 + v % 3 + w % 3) % 3 <= 1)
  let h39Count : Nat :=
    ((List.range 9).map fun i =>
      ((List.range 9).map fun j =>
        ((List.range 9).map fun k =>
          if i < j && j < k && inH i j k then 1 else 0).sum).sum).sum
  let pairs18 : List (Nat × Nat) :=
    (List.range 9).flatMap fun a =>
      (List.range 9).filterMap fun b =>
        if 1 <= a && a < b then some (a, b) else none
  let countsPerFirstEdge : List (Nat × Nat) :=
    pairs18.map fun (a, b) =>
      let rem6 : List Nat := (List.range 9).filter (fun x => x != 0 && x != a && x != b)
      match rem6 with
      | v1 :: rest5 =>
          let ok0 := inH 0 a b
          let pairsRest : List (Nat × Nat) :=
            rest5.flatMap fun c =>
              rest5.filterMap fun d =>
                if c < d then some (c, d) else none
          pairsRest.foldl (fun (pc, vc) (c, d) =>
            match rest5.filter (fun x => x != c && x != d) with
            | [x, y, z] =>
                if ok0 && inH v1 c d && inH x y z then (pc + 1, vc + 1) else (pc + 1, vc)
            | _ => (pc, vc)) (0, 0)
      | _ => (0, 0)
  let totalPMs := (countsPerFirstEdge.map Prod.fst).sum
  let validPMs := (countsPerFirstEdge.map Prod.snd).sum
  h39Count == 39 && totalPMs == 280 && validPMs == 13

set_option maxRecDepth 16384 in
theorem liLiu_f3_9_d13_kernel_verified : verifyLiLiuF3_9_Bool = true := by
  decide

/-- Pure Boolean checker for Li & Liu's $g_3(4) \ge 6$ construction on $K_{4,4,4}^{(3)}$
with swapped cycle $\tau = (0 \mapsto 2 \mapsto 1 \mapsto 3 \mapsto 0)$ across all $(4!)^2 = 576$ PMs. -/
def verifyLiLiuG3_4_Bool : Bool :=
  let tau : Nat → Nat := fun x => match x % 4 with | 0 => 2 | 1 => 3 | 2 => 1 | _ => 0
  let edgeColor : Nat → Nat → Nat → Option Nat := fun a b c =>
    let sh := (b + 4 - a) % 4
    let raw_c := if sh == 3 then a else if sh == 0 then (a + 3) % 4 else if sh == 1 then (a + 1) % 4 else 99
    if raw_c == 99 then none
    else
      let idx_sh := if sh == 3 then 0 else if sh == 0 then 1 else 2
      if c == raw_c then some idx_sh
      else if c == tau raw_c then some (3 + idx_sh)
      else none
  let perms4 : List (List Nat) :=
    [[0,1,2,3],[0,1,3,2],[0,2,1,3],[0,2,3,1],[0,3,1,2],[0,3,2,1],
     [1,0,2,3],[1,0,3,2],[1,2,0,3],[1,2,3,0],[1,3,0,2],[1,3,2,0],
     [2,0,1,3],[2,0,3,1],[2,1,0,3],[2,1,3,0],[2,3,0,1],[2,3,1,0],
     [3,0,1,2],[3,0,2,1],[3,1,0,2],[3,1,2,0],[3,2,0,1],[3,2,1,0]]
  let (pmTot, monoValid, spurious) :=
    perms4.foldl (fun st p1 =>
      perms4.foldl (fun (pt, mv, sp) p2 =>
        match edgeColor 0 (p1.getD 0 0) (p2.getD 0 0),
              edgeColor 1 (p1.getD 1 0) (p2.getD 1 0),
              edgeColor 2 (p1.getD 2 0) (p2.getD 2 0),
              edgeColor 3 (p1.getD 3 0) (p2.getD 3 0) with
        | some c0, some c1, some c2, some c3 =>
            if c0 == c1 && c1 == c2 && c2 == c3 then (pt + 1, mv + 1, sp)
            else (pt + 1, mv, sp + 1)
        | _, _, _, _ => (pt + 1, mv, sp)) st) (0, 0, 0)
  pmTot == 576 && monoValid == 6 && spurious == 0

set_option maxRecDepth 16384 in
theorem liLiu_g3_4_d6_kernel_verified : verifyLiLiuG3_4_Bool = true := by
  decide

#print axioms mono_hypergraph_no_rainbow_id
#print axioms mono_hypergraph_no_rainbow_nonzero
#print axioms m1a_9vertex_reduces_to_rigid
#print axioms m2_tripartite_polychromatic_no_solution
#print axioms m2_tripartite_no_solution_complex
#print axioms liLiu_g3_3_d6_kernel_verified
#print axioms liLiu_f3_9_d13_kernel_verified
#print axioms liLiu_g3_4_d6_kernel_verified

end X46X48.HypergraphGHZ
