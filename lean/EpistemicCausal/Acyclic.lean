/-
  A Lean-only axiom: no causal cycles between individual events. Hand-written.
  OWL 2 DL cannot state it, because `isCausallyUpstreamOf` is transitive, hence not simple. It is about causation only:
  between types, in a causal model, feedback is a matter for the model.
-/
import EpistemicCausal.Model

namespace EpistemicCausal
universe u v
open SignatureEc PropertyHierarchyEc PropertyCharacteristicsEc

/-- The module with acyclic causation. -/
class TheoryAcyclic (E : Type u) (L : outParam (Type v)) extends TheoryWithKeysEc E L where
  /-- Nothing is causally upstream of itself. -/
  upstream_irrefl : ∀ x, ¬ ec_isCausallyUpstreamOf x x

/-- Then an effect is never upstream of its cause, and so never causes it. -/
theorem no_backward_causation {E : Type u} {L : Type v} [TheoryAcyclic E L] (c e : E) (h : ec_causes (L := L) c e) :
    ¬ ec_isCausallyUpstreamOf (L := L) e c ∧ ¬ ec_causes (L := L) e c := by
  have hu := ec_causes_sub_ec_isCausallyUpstreamOf c e h
  have key : ¬ ec_isCausallyUpstreamOf (L := L) e c := fun h' =>
    TheoryAcyclic.upstream_irrefl c (ec_isCausallyUpstreamOf_trans c e c hu h')
  exact ⟨key, fun h' => key (ec_causes_sub_ec_isCausallyUpstreamOf e c h')⟩

/-- Acyclicity is consistent with the module, and every class keeps an instance (it is the same model). -/
theorem acyclic_consistent : Nonempty (Σ (E : Type) (L : Type), TheoryAcyclic E L) :=
  ⟨⟨Model.E, Model.L, { Model.model with upstream_irrefl := (by decide +kernel : ∀ x, ¬ Model.ec_isCausallyUpstreamOf x x) }⟩⟩

end EpistemicCausal
