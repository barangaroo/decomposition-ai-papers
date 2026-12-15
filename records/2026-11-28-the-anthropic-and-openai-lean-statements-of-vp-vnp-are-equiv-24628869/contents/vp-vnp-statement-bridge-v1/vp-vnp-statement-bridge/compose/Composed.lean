import Solution
import VPVNPBridge

/-! # OpenAI's headline statement, proved from Anthropic's proof

Anthropic's `Solution.separation` (their proof of `Statement.Separation`, built unmodified)
composed with `VPVNPBridge.openai_of_separation`. Here `Statement` is Anthropic's own module,
not a copy.
-/

open OAI.Computability.VPVNP.Valiant

universe u

theorem openai_statement_from_anthropic (F : Type u) [Field F] :
    (Project.IsVP : Project.Family F (fun n => Fin n × Bool) → Prop) ≠ Project.IsVNP :=
  VPVNPBridge.openai_of_separation Solution.separation F

#print axioms openai_statement_from_anthropic
