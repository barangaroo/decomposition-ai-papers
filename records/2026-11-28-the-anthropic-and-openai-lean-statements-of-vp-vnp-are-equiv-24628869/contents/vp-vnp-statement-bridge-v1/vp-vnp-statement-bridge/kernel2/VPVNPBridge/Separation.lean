import VPVNPBridge.VNP

/-! # OpenAI's headline statement implies Anthropic's `Separation`

`separation_of_openai` takes OpenAI's `vp_ne_vnp` statement (for every field, `IsVP ≠ IsVNP` on
families indexed by `Fin n × Bool`) as a hypothesis and derives `Statement.Separation`
(`VP F ⊂ VNP F` for every field). It does not refer to the upstream `vp_ne_vnp` declaration (left without a proof in the challenge file),
and no OpenAI proof is present in this package.
-/

open MvPolynomial

namespace VPVNPBridge

universe u

open OAI.Computability.VPVNP.Valiant

variable {F : Type u} [Field F]

/-- In OpenAI's definitions, VP is contained in VNP (no witness bits). -/
theorem isVP_imp_isVNP (σ : ℕ → Type) [∀ n, Fintype (σ n)] (p : Project.Family F σ)
    (h : Project.IsVP p) : Project.IsVNP p := by
  classical
  obtain ⟨⟨hc, hd⟩, s, hs, hcomp⟩ := id h
  refine ⟨⟨hc, hd⟩, fun _ => Fin 0, fun _ => inferInstance, fun n => rename Sum.inl (p n),
    ⟨0, 0, 0, fun n _ => by simp⟩,
    ⟨⟨pb_mono hc fun n => ?_, pb_mono hd fun n => ?_⟩, s, hs, fun n => ?_⟩, fun n => ?_⟩
  · simp [Fintype.card_sum]
  · exact totalDegree_rename_le _ _
  · exact computes_O_subst (rename Sum.inl).toRingHom (fun a => rename_C _ a)
      (fun j => Or.inl ⟨Sum.inl j, (rename_X _ j).symm⟩) (hcomp n)
  · rw [Finset.sum_eq_single (fun _ => false)
      (fun b _ hb => absurd (Subsingleton.elim b _) hb)
      (fun hne => absurd (Finset.mem_univ _) hne)]
    show p n = eval₂ C _ (rename Sum.inl (p n))
    rw [eval₂_rename, Sum.elim_comp_inl, eval₂_eta]

/-- OpenAI's headline statement implies Anthropic's `Separation`. -/
theorem separation_of_openai
    (h : ∀ (F : Type u) [Field F],
      (Project.IsVP : Project.Family F (fun n => Fin n × Bool) → Prop) ≠ Project.IsVNP) :
    Statement.Separation.{u} := by
  intro F _
  rw [Set.ssubset_def]
  refine ⟨fun f hf => ?_, fun hsub => h F ?_⟩
  · exact (isVNP_iff f.vars f.poly).mp
      (isVP_imp_isVNP _ _ ((isVP_iff f.vars f.poly).mpr hf))
  · funext p
    apply propext
    exact ⟨isVP_imp_isVNP _ p, fun hp => (isVP_iff _ p).mpr (hsub ((isVNP_iff _ p).mp hp))⟩

end VPVNPBridge

