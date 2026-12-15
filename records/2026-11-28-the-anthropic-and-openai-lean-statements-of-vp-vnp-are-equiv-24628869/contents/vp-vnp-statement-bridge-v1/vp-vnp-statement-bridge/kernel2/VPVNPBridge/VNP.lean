import VPVNPBridge.VP

/-! # The two definitions of VNP agree

`isVNP_iff`: for every field `F` and every indexed family `p`, OpenAI's `Project.IsVNP p` holds iff
the bundled family lies in `Statement.VNP F`.
-/

open MvPolynomial

namespace VPVNPBridge

universe u

open OAI.Computability.VPVNP.Valiant

variable {F : Type u} [Field F]

/-- OpenAI's gate count does not grow when variables are replaced by variables or scalars. -/
theorem computes_O_subst {α β : Type} (φ : MvPolynomial α F →+* MvPolynomial β F)
    (hC : ∀ a, φ (C a) = C a)
    (hX : ∀ j, (∃ k, X k = φ (X j)) ∨ (∃ c, C c = φ (X j)))
    {s : ℕ} {q : MvPolynomial α F} (h : Project.Computes s q) : Project.Computes s (φ q) := by
  obtain ⟨v, hq, hv⟩ := h
  have av : ∀ (k : ℕ) (x : MvPolynomial α F),
      ((∃ j : α, X j = x) ∨ (∃ a : F, C a = x) ∨ ∃ j : Fin s, j.val < k ∧ v j = x) →
      ((∃ j : β, X j = φ x) ∨ (∃ a : F, C a = φ x) ∨
        ∃ j : Fin s, j.val < k ∧ φ (v j) = φ x) := by
    rintro k x (⟨j, rfl⟩ | ⟨a, rfl⟩ | ⟨j, hj, rfl⟩)
    · rcases hX j with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inl ⟨a, (hC a).symm⟩)
    · exact Or.inr (Or.inr ⟨j, hj, rfl⟩)
  refine ⟨fun i => φ (v i), av s q hq, fun i => ?_⟩
  obtain ⟨a, b, ha, hb, hop⟩ := hv i
  refine ⟨φ a, φ b, av i.val a ha, av i.val b hb, ?_⟩
  rcases hop with h | h | h
  · exact Or.inl (by show φ (v i) = _; rw [h, map_add])
  · exact Or.inr (Or.inl (by show φ (v i) = _; rw [h, map_sub]))
  · exact Or.inr (Or.inr (by show φ (v i) = _; rw [h, map_mul]))

theorem totalDegree_aeval_le {α β : Type} (h : α → MvPolynomial β F)
    (hh : ∀ i, (h i).totalDegree ≤ 1) (q : MvPolynomial α F) :
    (aeval h q).totalDegree ≤ q.totalDegree := by
  conv_lhs => rw [q.as_sum]
  rw [map_sum]
  refine totalDegree_finsetSum_le fun m hm => ?_
  rw [aeval_monomial]
  calc (algebraMap F (MvPolynomial β F) (q.coeff m) * m.prod fun i k => h i ^ k).totalDegree
      ≤ (algebraMap F (MvPolynomial β F) (q.coeff m)).totalDegree +
          (m.prod fun i k => h i ^ k).totalDegree := totalDegree_mul _ _
    _ ≤ 0 + ∑ i ∈ m.support, (h i ^ m i).totalDegree :=
        add_le_add (by rw [algebraMap_eq, totalDegree_C]) (totalDegree_finsetProd _ _)
    _ ≤ ∑ i ∈ m.support, m i := by
        rw [zero_add]
        refine Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans ?_
        have := hh i
        nlinarith
    _ ≤ q.totalDegree := le_totalDegree hm

theorem sum_inst_irrel {α M : Type*} [AddCommMonoid M] (i1 i2 : Fintype α) (f : α → M) :
    (@Finset.univ α i1).sum f = (@Finset.univ α i2).sum f := by
  have h : i1 = i2 := Subsingleton.elim _ _
  subst h
  rfl

theorem pb_mono {f g : ℕ → ℕ} (hf : Project.PolynomiallyBounded f) (hgf : ∀ n, g n ≤ f n) :
    Project.PolynomiallyBounded g := by
  obtain ⟨A, d, N, h⟩ := hf
  exact ⟨A, d, N, fun n hn => (hgf n).trans (h n hn)⟩

/-- The two definitions of VNP agree on every family, over every field. -/
theorem isVNP_iff (σ : ℕ → Type) [∀ n, Fintype (σ n)] (p : Project.Family F σ) :
    Project.IsVNP p ↔ bundle σ p ∈ Statement.VNP F := by
  classical
  constructor
  · rintro ⟨hpf, W, inst, g, hW, hg, hsum⟩
    let r : ℕ → ℕ := fun n => Fintype.card (W n)
    let e : ∀ n, W n ≃ Fin (r n) := fun n => Fintype.equivFin (W n)
    let g' : ∀ n, MvPolynomial (σ n ⊕ Fin (r n)) F :=
      fun n => rename (Sum.map id (e n)) (g n)
    refine ⟨r, g', ?_, ?_⟩
    · refine (isVP_iff (fun n => σ n ⊕ Fin (r n)) g').mp ?_
      obtain ⟨⟨hc, hd⟩, s, hs, hcomp⟩ := hg
      refine ⟨⟨pb_mono hc fun n => ?_, pb_mono hd fun n => ?_⟩, s, hs, fun n => ?_⟩
      · exact le_of_eq (Fintype.card_congr (Equiv.sumCongr (Equiv.refl _) (e n).symm))
      · exact totalDegree_rename_le _ _
      · exact computes_O_subst (rename (Sum.map id (e n))).toRingHom (fun a => rename_C _ a)
          (fun j => Or.inl ⟨Sum.map id (e n) j, (rename_X _ j).symm⟩) (hcomp n)
    · intro n
      show p n = _
      rw [hsum n]
      refine Fintype.sum_equiv (Equiv.arrowCongr (e n) (Equiv.refl Bool)) _ _ fun y => ?_
      show _ = aeval _ (rename (Sum.map id (e n)) (g n))
      rw [aeval_rename, aeval_def, algebraMap_eq]
      have hfun : ((Sum.elim X fun i =>
            if (Equiv.arrowCongr (e n) (Equiv.refl Bool) y) i
              then (1 : MvPolynomial (σ n) F) else 0) ∘ Sum.map id (e n)) =
          Sum.elim X (fun i => C (if y i then (1 : F) else 0)) := by
        funext j
        cases j with
        | inl a => rfl
        | inr w => by_cases hy : y w <;> simp [hy]
      rw [hfun]
      rfl
  · rintro ⟨r, g, hg, hsum⟩
    have hg' : Project.IsVP g := (isVP_iff (fun n => σ n ⊕ Fin (r n)) g).mpr hg
    obtain ⟨⟨hc, hd⟩, s, hs, hcomp⟩ := id hg'
    have hterm : ∀ n (y : Fin (r n) → Bool),
        aeval (Sum.elim X fun i => if y i then (1 : MvPolynomial (σ n) F) else 0) (g n) =
        eval₂Hom C (Sum.elim X (fun i => C (if y i then (1 : F) else 0))) (g n) := by
      intro n y
      rw [aeval_def, algebraMap_eq]
      have hfun : (Sum.elim X fun i => if y i then (1 : MvPolynomial (σ n) F) else 0) =
          Sum.elim X (fun i => C (if y i then (1 : F) else 0)) := by
        funext j
        cases j with
        | inl a => rfl
        | inr w => by_cases hy : y w <;> simp [hy]
      rw [hfun]
      rfl
    refine ⟨⟨pb_mono hc fun n => ?_, pb_mono hd fun n => ?_⟩, fun n => Fin (r n),
      fun n => inferInstance, g, pb_mono hc fun n => ?_, hg', fun n => ?_⟩
    · rw [Fintype.card_sum]
      exact Nat.le_add_right _ _
    · show (p n).totalDegree ≤ _
      rw [show p n = _ from hsum n]
      refine totalDegree_finsetSum_le fun y _ => totalDegree_aeval_le _ (fun i => ?_) _
      cases i with
      | inl a => exact (totalDegree_X a).le
      | inr w => by_cases hy : y w <;> simp [hy]
    · rw [Fintype.card_sum, Fintype.card_fin]
      exact Nat.le_add_left _ _
    · rw [show p n = _ from hsum n]
      refine (Finset.sum_congr rfl fun y _ => hterm n y).trans ?_
      exact sum_inst_irrel _ _ _

end VPVNPBridge

