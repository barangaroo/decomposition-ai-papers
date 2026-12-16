import Solution.Decoupled.FirstProbe
import Solution.Parallel.Defs

/-!
# Multi-Coordinate Dyadic Hitting Lemma (`Solution.Parallel.FirstProbe`)

Formalizes Lemma 10.1 of `PROOF.md` via a zero-duplication reduction to
`Decoupled.dec_dyadic_first_probe_hitting_agree` (Lemma 8.1):
for each coordinate `j : Fin (w₁ + 1)`, constructs the 1-probe `DecCacheStruct`
`coordStruct hS st v₀ j` whose first-probe agreement with `v₀` equals
`{x ∈ active(v) ∩ active(v₀) : a_j(v₀, x) ∈ A(v, x)}`, invokes Lemma 8.1 at threshold
`ε / (w₁ + 1)`, and takes the union `Q := ⋃ j, Q_j` and `U' := ⋃ j, U'_j`.
-/

namespace CellProbeMembership.Parallel

open CellProbeMembership.Internal
open CellProbeMembership.Decoupled
open scoped Classical

/-- Build a depth-1 `DecCacheStruct` encoding the `j`-th Round-1 coordinate of `v₀`
against `A(v, x)` of `st` (requires `2 ≤ S` so the sentinel `(a + 1) % S ≠ a`). -/
noncomputable def coordStruct {u bCell S w₁ B : ℕ} {rest : List ℕ} {ρ : ℝ}
    {U : Finset (Fin (2 ^ u))} (hS : 0 < S)
    (st : ParCacheStruct u bCell S ((w₁ + 1) :: rest) B ρ U)
    (v₀ : Fin st.numCache) (j : Fin (w₁ + 1)) :
    DecCacheStruct u bCell S 1 B ρ U where
  numCache := st.numCache
  hNumPos := st.hNumPos
  hNumLe := st.hNumLe
  active := st.active
  hActiveSub := st.hActiveSub
  hActiveCard := st.hActiveCard
  rtree v x :=
    let a0 : Fin S := (st.rtree v₀ x).rootAddrAt hS j.val
    let addr : Fin S :=
      if v = v₀ ∨ a0 ∈ st.addrSet v x then a0
      else ⟨(a0.val + 1) % S, Nat.mod_lt _ hS⟩
    .read addr (fun _ => .halt false)
  hDepth _ _ _ := by simp [ROTree.depth]

private lemma coordStruct_a1 {u bCell S w₁ B : ℕ} {rest : List ℕ} {ρ : ℝ}
    {U : Finset (Fin (2 ^ u))} (hS : 0 < S)
    (st : ParCacheStruct u bCell S ((w₁ + 1) :: rest) B ρ U)
    (v₀ : Fin st.numCache) (j : Fin (w₁ + 1)) (v : Fin st.numCache) (x : Fin (2 ^ u)) :
    (coordStruct hS st v₀ j).a1 hS v x =
      if v = v₀ ∨ (st.rtree v₀ x).rootAddrAt hS j.val ∈ st.addrSet v x
      then (st.rtree v₀ x).rootAddrAt hS j.val
      else ⟨(((st.rtree v₀ x).rootAddrAt hS j.val).val + 1) % S, Nat.mod_lt _ hS⟩ := by
  rfl

private lemma coordStruct_a1_v0 {u bCell S w₁ B : ℕ} {rest : List ℕ} {ρ : ℝ}
    {U : Finset (Fin (2 ^ u))} (hS : 0 < S)
    (st : ParCacheStruct u bCell S ((w₁ + 1) :: rest) B ρ U)
    (v₀ : Fin st.numCache) (j : Fin (w₁ + 1)) (x : Fin (2 ^ u)) :
    (coordStruct hS st v₀ j).a1 hS v₀ x = (st.rtree v₀ x).rootAddrAt hS j.val := by
  simp [coordStruct_a1]

private lemma succ_mod_ne_self {S : ℕ} (hS2 : 2 ≤ S) (a : Fin S) :
    (⟨(a.val + 1) % S, Nat.mod_lt _ (by omega)⟩ : Fin S) ≠ a := by
  intro h
  have hv : (a.val + 1) % S = a.val := congrArg Fin.val h
  by_cases hlast : a.val + 1 < S
  · rw [Nat.mod_eq_of_lt hlast] at hv; omega
  · have heq : a.val + 1 = S := by omega
    rw [heq, Nat.mod_self] at hv; omega

private lemma coordStruct_probeAgree_iff {u bCell S w₁ B : ℕ} {rest : List ℕ} {ρ : ℝ}
    {U : Finset (Fin (2 ^ u))} (hS2 : 2 ≤ S)
    (st : ParCacheStruct u bCell S ((w₁ + 1) :: rest) B ρ U)
    (hrr : ∀ v, ∀ x ∈ st.active v, (st.rtree v x).IsRootNonempty)
    (v₀ v : Fin st.numCache) (j : Fin (w₁ + 1)) (x : Fin (2 ^ u)) :
    x ∈ (coordStruct (by omega) st v₀ j).probeAgree (by omega) v v₀ ↔
      x ∈ st.active v ∧ x ∈ st.active v₀ ∧
        (st.rtree v₀ x).rootAddrAt (by omega) j.val ∈ st.addrSet v x := by
  have hS : 0 < S := by omega
  simp only [DecCacheStruct.probeAgree, Finset.mem_filter, Finset.mem_inter]
  constructor
  · rintro ⟨⟨hxv, hxv0⟩, ha⟩
    refine ⟨hxv, hxv0, ?_⟩
    rw [coordStruct_a1, coordStruct_a1_v0] at ha
    split_ifs at ha with hor
    · rcases hor with hv_eq | hmem
      · subst hv_eq
        exact ParROTree.rootAddrAt_mem_rootAddrSet hS (hrr v x hxv) j.val
      · exact hmem
    · exact False.elim (succ_mod_ne_self hS2 _ ha)
  · rintro ⟨hxv, hxv0, hmem⟩
    refine ⟨⟨hxv, hxv0⟩, ?_⟩
    rw [coordStruct_a1, coordStruct_a1_v0, ite_eq_left (Or.inr hmem)]

/-- **Lemma 10.1 (Multi-Coordinate Dyadic Hitting — zero `u`-dependence):**
given a root-nonempty `ParCacheStruct` of round profile `(w₁ + 1) :: rest`, produces `(Q, U')`
with `|Q| ≤ (w₁ + 1) * (k + 1) * s`, `U' ⊆ active v₀`, `uTarget / 2 ≤ |U'| ≤ 2 (w₁ + 1) (k + 1) uTarget`,
every `x ∈ U'` having `A(v₀, x) ∩ Q ≠ ∅`, and every heavy snapshot `v` with
`|probeOverlap v v₀| ≥ ε |U|` hitting at least `(ε / (w₁ + 1)) / (128 k) * uTarget` keys in `U'`. -/
theorem par_dyadic_first_probe_hitting
    {u bCell S w₁ B k : ℕ} {rest : List ℕ} {ρ : ℝ} {U : Finset (Fin (2 ^ u))}
    (hk24 : 24 ≤ k)
    (hS2 : 2 ≤ S)
    (st : ParCacheStruct u bCell S ((w₁ + 1) :: rest) B ρ U)
    (hrr : ∀ v, ∀ x ∈ st.active v, (st.rtree v x).IsRootNonempty)
    (v₀ : Fin st.numCache)
    (ε : ℝ) (hε_pos : 0 < ε) (hε_le : ε ≤ ρ / 2) (hρ_le : ρ ≤ 1)
    (h4S_le : 4 * (S : ℝ) / (ε / ((w₁ + 1 : ℕ) : ℝ)) ≤ (2 : ℝ) ^ k)
    (s : ℕ) (hs_pos : 1 ≤ s) (hs_le : s ≤ S)
    (hs_hyp : 400 * (k : ℝ) * ((B + k : ℕ) : ℝ) / (ε / ((w₁ + 1 : ℕ) : ℝ)) ≤ (s : ℝ))
    (hu_hyp : 2 * ((B + k : ℕ) : ℝ) ≤
      (ε / ((w₁ + 1 : ℕ) : ℝ)) *
        ((ε / ((w₁ + 1 : ℕ) : ℝ)) * (s : ℝ) / (128 * (S : ℝ) * (k : ℝ)) * (U.card : ℝ)) /
        (512 * (k : ℝ))) :
    let W : ℕ := w₁ + 1
    let ε' : ℝ := ε / (W : ℝ)
    let uTarget : ℝ := ε' * (s : ℝ) / (128 * (S : ℝ) * (k : ℝ)) * (U.card : ℝ)
    ∃ (Q : Finset (Fin S)) (U' : Finset (Fin (2 ^ u))),
      Q.card ≤ W * (k + 1) * s ∧
      U' ⊆ st.active v₀ ∧
      (1 / 2 : ℝ) * uTarget ≤ (U'.card : ℝ) ∧
      (U'.card : ℝ) ≤ 2 * (W : ℝ) * ((k + 1 : ℕ) : ℝ) * uTarget ∧
      (∀ x ∈ U', (st.addrSet v₀ x ∩ Q).Nonempty) ∧
      (∀ v : Fin st.numCache,
        ε * (U.card : ℝ) ≤ ((st.probeOverlap v v₀).card : ℝ) →
        ε' / (128 * (k : ℝ)) * uTarget ≤
          (((U' ∩ st.active v).filter (fun x => (st.addrSet v x ∩ Q).Nonempty)).card : ℝ)) := by
  dsimp only
  have hS : 0 < S := by omega
  let W : ℕ := w₁ + 1
  set ε' : ℝ := ε / (W : ℝ)
  set uTarget : ℝ := ε' * (s : ℝ) / (128 * (S : ℝ) * (k : ℝ)) * (U.card : ℝ)
  have hW_pos : (0 : ℝ) < (W : ℝ) := by positivity
  have hW_ge1 : (1 : ℝ) ≤ (W : ℝ) := by exact_mod_cast (show 1 ≤ W by omega)
  have hε'_pos : 0 < ε' := div_pos hε_pos hW_pos
  have hε'_le_ε : ε' ≤ ε := div_le_self hε_pos.le hW_ge1
  have hε'_le : ε' ≤ ρ / 2 := le_trans hε'_le_ε hε_le
  -- Apply Lemma 8.1 (`dec_dyadic_first_probe_hitting_agree`) independently to each coordinate `j : Fin W`.
  have hcoord : ∀ j : Fin W,
      ∃ (Qj : Finset (Fin S)) (Uj : Finset (Fin (2 ^ u))),
        Qj.card ≤ (k + 1) * s ∧
        Uj ⊆ st.active v₀ ∧
        (1 / 2 : ℝ) * uTarget ≤ (Uj.card : ℝ) ∧
        (Uj.card : ℝ) ≤ 2 * ((k + 1 : ℕ) : ℝ) * uTarget ∧
        (∀ x ∈ Uj, (st.rtree v₀ x).rootAddrAt hS j.val ∈ Qj) ∧
        (∀ v : Fin st.numCache,
          ε' * (U.card : ℝ) ≤ (((coordStruct hS st v₀ j).probeAgree hS v v₀).card : ℝ) →
          ε' / (128 * (k : ℝ)) * uTarget ≤
            (((Uj ∩ (coordStruct hS st v₀ j).probeAgree hS v v₀).filter
              (fun x => (coordStruct hS st v₀ j).a1 hS v x ∈ Qj)).card : ℝ)) := by
    intro j
    have h := dec_dyadic_first_probe_hitting_agree hk24 hS (coordStruct hS st v₀ j) v₀
      ε' hε'_pos hε'_le hρ_le h4S_le s hs_pos hs_le hs_hyp hu_hyp
    dsimp only at h
    obtain ⟨Qj, Uj, h1, h2, h3, h4, h5, h6⟩ := h
    refine ⟨Qj, Uj, h1, h2, h3, h4, ?_, h6⟩
    intro x hx
    simpa [coordStruct_a1_v0] using h5 x hx
  let Qj : Fin W → Finset (Fin S) := fun j => Classical.choose (hcoord j)
  let Uj : Fin W → Finset (Fin (2 ^ u)) := fun j => Classical.choose (Classical.choose_spec (hcoord j))
  have hspec : ∀ j : Fin W,
      (Qj j).card ≤ (k + 1) * s ∧
      Uj j ⊆ st.active v₀ ∧
      (1 / 2 : ℝ) * uTarget ≤ ((Uj j).card : ℝ) ∧
      ((Uj j).card : ℝ) ≤ 2 * ((k + 1 : ℕ) : ℝ) * uTarget ∧
      (∀ x ∈ Uj j, (st.rtree v₀ x).rootAddrAt hS j.val ∈ Qj j) ∧
      (∀ v : Fin st.numCache,
        ε' * (U.card : ℝ) ≤ (((coordStruct hS st v₀ j).probeAgree hS v v₀).card : ℝ) →
        ε' / (128 * (k : ℝ)) * uTarget ≤
          (((Uj j ∩ (coordStruct hS st v₀ j).probeAgree hS v v₀).filter
            (fun x => (coordStruct hS st v₀ j).a1 hS v x ∈ Qj j)).card : ℝ)) :=
    fun j => Classical.choose_spec (Classical.choose_spec (hcoord j))
  let Q : Finset (Fin S) := Finset.univ.biUnion Qj
  let U' : Finset (Fin (2 ^ u)) := Finset.univ.biUnion Uj
  refine ⟨Q, U', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) `|Q| ≤ W * (k + 1) * s`
    calc Q.card ≤ ∑ j : Fin W, (Qj j).card := Finset.card_biUnion_le
      _ ≤ ∑ _j : Fin W, (k + 1) * s := Finset.sum_le_sum fun j _ => (hspec j).1
      _ = W * ((k + 1) * s) := by simp
      _ = W * (k + 1) * s := by ring
  · -- (2a) `U' ⊆ active v₀`
    intro x hx
    rw [Finset.mem_biUnion] at hx
    obtain ⟨j, _, hxj⟩ := hx
    exact (hspec j).2.1 hxj
  · -- (2b) `(1 / 2) * uTarget ≤ |U'|`
    let j0 : Fin W := ⟨0, by omega⟩
    have hsub : Uj j0 ⊆ U' := Finset.subset_biUnion_of_mem Uj (Finset.mem_univ j0)
    exact le_trans (hspec j0).2.2.1 (by exact_mod_cast Finset.card_le_card hsub)
  · -- (2c) `|U'| ≤ 2 * W * (k + 1) * uTarget`
    have hcard : (U'.card : ℝ) ≤ ∑ j : Fin W, ((Uj j).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    calc (U'.card : ℝ) ≤ ∑ j : Fin W, ((Uj j).card : ℝ) := hcard
      _ ≤ ∑ _j : Fin W, (2 * ((k + 1 : ℕ) : ℝ) * uTarget) :=
          Finset.sum_le_sum fun j _ => (hspec j).2.2.2.1
      _ = (W : ℝ) * (2 * ((k + 1 : ℕ) : ℝ) * uTarget) := by simp
      _ = 2 * (W : ℝ) * ((k + 1 : ℕ) : ℝ) * uTarget := by ring
  · -- (3) `∀ x ∈ U', (addrSet v₀ x ∩ Q).Nonempty`
    intro x hx
    rw [Finset.mem_biUnion] at hx
    obtain ⟨j, _, hxj⟩ := hx
    have hxv0 : x ∈ st.active v₀ := (hspec j).2.1 hxj
    refine ⟨(st.rtree v₀ x).rootAddrAt hS j.val, Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
    · exact ParROTree.rootAddrAt_mem_rootAddrSet hS (hrr v₀ x hxv0) j.val
    · exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, (hspec j).2.2.2.2.1 x hxj⟩
  · -- (4) Hitting count for every `v` with `|probeOverlap v v₀| ≥ ε * |U|`
    intro v hv
    have hcover : st.probeOverlap v v₀ ⊆
        Finset.univ.biUnion (fun j : Fin W => (coordStruct hS st v₀ j).probeAgree hS v v₀) := by
      intro x hx
      rw [ParCacheStruct.probeOverlap, Finset.mem_filter, Finset.mem_inter] at hx
      obtain ⟨⟨hxv, hxv0⟩, ⟨c, hc⟩⟩ := hx
      rw [Finset.mem_inter] at hc
      obtain ⟨j, hj⟩ := ParROTree.exists_rootAddrAt_eq_of_mem hS (st.hWidths v₀ x hxv0) hc.2
      refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, ?_⟩
      rw [coordStruct_probeAgree_iff hS2 st hrr v₀ v j x]
      exact ⟨hxv, hxv0, hj.symm ▸ hc.1⟩
    have hsum : ((st.probeOverlap v v₀).card : ℝ) ≤
        ∑ j : Fin W, (((coordStruct hS st v₀ j).probeAgree hS v v₀).card : ℝ) := by
      exact_mod_cast le_trans (Finset.card_le_card hcover) Finset.card_biUnion_le
    have hex_j : ∃ j : Fin W,
        ε' * (U.card : ℝ) ≤ (((coordStruct hS st v₀ j).probeAgree hS v v₀).card : ℝ) := by
      by_contra hall
      push Not at hall
      have hlt : ∑ j : Fin W, (((coordStruct hS st v₀ j).probeAgree hS v v₀).card : ℝ) <
          ∑ _j : Fin W, (ε' * (U.card : ℝ)) :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun j _ => hall j)
      have hsum_eq : ∑ _j : Fin W, (ε' * (U.card : ℝ)) = ε * (U.card : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        dsimp [ε']; field_simp [hW_pos.ne']
      linarith
    obtain ⟨j, hj⟩ := hex_j
    have hhit := (hspec j).2.2.2.2.2 v hj
    refine le_trans hhit ?_
    have hsub :
        (Uj j ∩ (coordStruct hS st v₀ j).probeAgree hS v v₀).filter
          (fun x => (coordStruct hS st v₀ j).a1 hS v x ∈ Qj j) ⊆
        (U' ∩ st.active v).filter (fun x => (st.addrSet v x ∩ Q).Nonempty) := by
      intro x hx
      rw [Finset.mem_filter, Finset.mem_inter] at hx ⊢
      obtain ⟨⟨hxUj, hxAg⟩, haQ⟩ := hx
      have hAg_iff := (coordStruct_probeAgree_iff hS2 st hrr v₀ v j x).mp hxAg
      have ha_eq : (coordStruct hS st v₀ j).a1 hS v x = (st.rtree v₀ x).rootAddrAt hS j.val := by
        rw [coordStruct_a1, ite_eq_left (Or.inr hAg_iff.2.2)]
      rw [ha_eq] at haQ
      refine ⟨⟨Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hxUj⟩, hAg_iff.1⟩, ?_⟩
      exact ⟨(st.rtree v₀ x).rootAddrAt hS j.val,
        Finset.mem_inter.mpr ⟨hAg_iff.2.2, Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, haQ⟩⟩⟩
    exact_mod_cast Finset.card_le_card hsub

end CellProbeMembership.Parallel
