import Moving
import Mathlib.Topology.Sequences

/-!
# Complex border rank in coordinates

The closure in the definition is the ordinary topology on every complex entry.
Both factors in a matrix product are unrestricted. An approximating decomposition
gives a list of matrices over the field of germs whose row span specializes to
the tensor slices. At the flattening bound this is a square change of basis.
-/
noncomputable section
namespace RankOneAddition
open Filter Topology
variable {I X Y J L F : Type} [Fintype J]

abbrev Tensor (F I X : Type) := I → X × X → F

def prod [Mul F] (u v : J → X → F) : J → X × X → F :=
  fun j p => u j p.1 * v j p.2

def SimpleSums (J : Type) [Fintype J] : Set (Tensor ℂ I X) :=
  {T | ∃ (A : I → J → ℂ) (u v : J → X → ℂ), ∀ i p, T i p = act (prod u v) (A i) p}

def BorderLE (T : Tensor ℂ I X) (r : ℕ) := T ∈ closure (SimpleSums (Fin r))

def BorderEq (T : Tensor ℂ I X) (r : ℕ) := BorderLE T r ∧ ∀ s, BorderLE T s → r ≤ s

theorem simple_mono [Fintype L] (h : Fintype.card J ≤ Fintype.card L) :
    (SimpleSums J : Set (Tensor ℂ I X)) ⊆ SimpleSums L := by
  classical
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h
  rintro T ⟨a,u,v,ht⟩
  let extend {D : Type} [Zero D] (f : J → D) : L → D :=
    fun l => if hl : ∃ j, e j = l then f hl.choose else 0
  have ex {D : Type} [Zero D] (f : J → D) (j : J) : extend f (e j) = f j := by
    have hj : ∃ k, e k = e j := ⟨j,rfl⟩
    dsimp only [extend]
    rw [dite_eq_left hj, e.injective hj.choose_spec]
  refine ⟨fun i => extend (a i), extend u, extend v, fun i p => ?_⟩
  rw [ht]
  apply Fintype.sum_of_injective e e.injective
  · intro l hl
    have hn : ¬∃ j, e j = l := hl
    simp [extend, hn]
  · intro j
    simp only [prod, ex]

theorem BorderLE.change {T : Tensor ℂ I X} {r : ℕ} (h : BorderLE T r)
    (hc : r ≤ Fintype.card J) : T ∈ closure (SimpleSums J) :=
  closure_mono (simple_mono (by simpa using hc : Fintype.card (Fin r) ≤ Fintype.card J)) h

theorem BorderLE.of_mem {T : Tensor ℂ I X} (h : T ∈ closure (SimpleSums J)) {r : ℕ}
    (hc : Fintype.card J ≤ r) : BorderLE T r :=
  closure_mono (simple_mono (by simpa using hc : Fintype.card J ≤ Fintype.card (Fin r))) h

theorem BorderLE.restrict {T : Tensor ℂ I X} {r : ℕ} (h : BorderLE T r) (a : L → I) (b : Y → X) :
    BorderLE (fun i p => T (a i) (b p.1, b p.2)) r := by
  let d : Tensor ℂ I X → Tensor ℂ L Y := fun t i p => t (a i) (b p.1,b p.2)
  have hd : Set.MapsTo d (SimpleSums (Fin r)) (SimpleSums (Fin r)) := by
    rintro t ⟨z,u,v,ht⟩
    exact ⟨z ∘ a, fun j => u j ∘ b, fun j => v j ∘ b, fun i p => ht (a i) (b p.1,b p.2)⟩
  have cd : Continuous d := continuous_pi fun i => continuous_pi fun p =>
    (continuous_apply _).comp (continuous_apply (a i))
  exact hd.closure cd h

/-- Every fixed slice is a limit of linear combinations of the indicated rows.
The weights are germs and need not themselves have limits. -/
def Rep (T : I → Y → ℂ) (Q : J → Y → K) :=
  ∀ i, ∃ x, ∀ j, Red (act Q x j) (T i j)

theorem reps [Fintype I] [Fintype X] {T : Tensor ℂ I X}
    (ht : T ∈ closure (SimpleSums J)) :
    ∃ (u v : J → X → K), Rep T (prod u v) := by
  obtain ⟨t,h,lim⟩ := mem_closure_iff_seq_limit.mp ht
  change ∀ n, ∃ (a : I → J → ℂ) (u v : J → X → ℂ),
    ∀ i p, t n i p = act (prod u v) (a i) p at h
  choose a u v he using h
  refine ⟨fun j x => seq (fun n => u n j x), fun j x => seq (fun n => v n j x), ?_⟩
  intro i
  refine ⟨fun j => seq (fun n => a n i j), fun p => ?_⟩
  have hend := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp lim i) p
  have hred : Red (seq (fun n => t n i p)) (T i p) :=
    Germ.coe_tendsto.mpr (hend.mono_left (Nat.cofinite_eq_atTop ▸ hyperfilter_le_cofinite))
  have eq : (fun n => t n i p) = ∑ j, (fun n => a n i j) *
      ((fun n => u n j p.1) * (fun n => v n j p.2)) := by
    funext n
    simp only [he, act, prod, Finset.sum_apply, Pi.mul_apply]
  rw [eq, map_sum] at hred
  simp only [map_mul] at hred
  exact hred

variable [Fintype I] [DecidableEq I]
variable {T : I → Y → ℂ} {Q : J → Y → K} {p : I → Y}

def Pivots (T : I → Y → ℂ) (p : I → Y) : Prop :=
  ∀ i j, T i (p j) = if i = j then 1 else 0

theorem pivFree {A : I → I → F} [Field F]
    (h : ∀ i j, A i j = if i = j then 1 else 0) : Free A := by
  intro x he i
  simpa [act,h] using he i

theorem Pivots.free (hp : Pivots T p) : Free T := by
  intro x he i
  exact pivFree (A := fun j l => T j (p l)) hp x (fun k => he (p k)) i

theorem Rep.change (h : Rep T Q) (hp : Pivots T p) :
    ∃ A : I → J → K, Free A ∧ ∀ i j, Red (act Q (A i) j) (T i j) := by
  choose a ha using h
  refine ⟨a, ?_, ha⟩
  have ht : Free (fun i => act Q (a i)) := hp.free.move ha
  intro x he
  apply ht x
  intro j
  rw [act_assoc]
  simp [act] at he ⊢
  simp [he]

theorem Rep.size (h : Rep T Q) (hp : Pivots T p) : Fintype.card I ≤ Fintype.card J := by
  obtain ⟨a, hf, _⟩ := h.change hp
  simpa only [Module.finrank_pi] using LinearMap.finrank_le_finrank_of_injective hf.inj

theorem Rep.free (h : Rep T Q) (hp : Pivots T p) (hc : Fintype.card I = Fintype.card J) :
    Free Q := by
  obtain ⟨a, hf, ha⟩ := h.change hp
  intro x he j
  obtain ⟨c, hc'⟩ := hf.solve hc x
  have ht : Free (fun i => act Q (a i)) := hp.free.move ha
  have hz : ∀ i, c i = 0 := ht c fun k => by
    rw [act_assoc, funext hc']
    exact he k
  rw [← hc']
  simp [act, hz]

/-- At equality in the flattening bound, finite pivot coordinates force a
finite limit and determine all of its entries. -/
theorem Rep.graph (h : Rep T Q) (hp : Pivots T p) (hc : Fintype.card I = Fintype.card J)
    (x : J → K) (y : I → ℂ) (hx : ∀ i, Red (act Q x (p i)) (y i)) (j : Y) :
    Red (act Q x j) (act T y j) := by
  obtain ⟨a, hf, ha⟩ := h.change hp
  obtain ⟨c, he⟩ := hf.solve hc x
  let V := fun i k => act Q (a i) (p k)
  let v := fun i k => T i (p k)
  have hV (i k) : Red (V i k) (v i k) := ha i (p k)
  have hred (i) : Red (act V c i) (act v y i) := by
    change Red (act (fun l => act Q (a l)) c (p i)) _
    rw [act_assoc, funext he]
    have hvi : act v y i = y i := by simp [act,v,show ∀ i k, T i (p k) = _ from hp]
    rw [hvi]
    exact hx i
  have hr := (pivFree (A := v) hp).reduce hV c y hred
  have hs := Red.act ha hr j
  rwa [act_assoc, funext he] at hs

theorem Rep.reduced (h : Rep T Q) (hp : Pivots T p) (hc : Fintype.card I = Fintype.card J)
    (x : J → K) (w : Y → ℂ) (hx : ∀ j, Red (act Q x j) (w j)) :
    ∃ y, ∀ j, w j = act T y j :=
  ⟨w ∘ p, fun j => (hx j).unique (h.graph hp hc x (w ∘ p) (fun i => hx (p i)) j)⟩

omit [Fintype I] [DecidableEq I] in
theorem Rep.scale (h : Rep T Q) (s : J → K) (hs : ∀ j, s j ≠ 0) :
    Rep T (fun j k => s j * Q j k) := by
  intro i
  obtain ⟨x, hx⟩ := h i
  refine ⟨fun j => x j / s j, fun k => ?_⟩
  have he : act (fun j k => s j * Q j k) (fun j => x j / s j) k = act Q x k :=
    Finset.sum_congr rfl fun j _ => by rw [← mul_assoc, div_mul_cancel₀ _ (hs j)]
  rw [he]
  exact hx k

end RankOneAddition
