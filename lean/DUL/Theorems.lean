/-
  Theorems that hold in every model of DUL (proved from the axioms, for arbitrary domains).
  The first four are the subsumptions that the HermiT reasoner infers but DUL.owl does not assert.
-/
import DUL.Axioms

namespace DUL
universe u v

section
variable {E : Type u} {L : Type v} [Theory E L]
open Signature Taxonomy Definitions Disjointness DomainRange PropertyHierarchy Inverses
  PropertyCharacteristics

/-- Every element of the domain is an `Entity` (OWL: `Entity ≡ owl:Thing`).
Reason: `hasPart` is reflexive and its domain is `Entity`. -/
theorem entity_universal (x : E) : Entity (L := L) x :=
  hasPart_domain x x (hasPart_refl x)

/-- `Transition ⊑ TimeIndexedRelation`: a transition is a situation that includes (hence is the
setting for, via `includesEntity`) a time interval. -/
theorem transition_is_timeIndexedRelation (x : E) (h : Transition (L := L) x) :
    TimeIndexedRelation (L := L) x := by
  obtain ⟨y, hy, ht⟩ := Transition_sub_some_includesTime_TimeInterval x h
  exact (TimeIndexedRelation_def x).2
    ⟨Transition_sub_Situation x h, y, includesEntity_sub_isSettingFor x y (includesTime_sub_includesEntity x y hy), ht⟩

/-- `WorkflowExecution ⊑ PlanExecution`. -/
theorem workflowExecution_is_planExecution (x : E) (h : WorkflowExecution (L := L) x) :
    PlanExecution (L := L) x := by
  obtain ⟨y, hs, hw⟩ := (WorkflowExecution_def x).1 h
  exact (PlanExecution_def x).2 ⟨y, hs, Workflow_sub_Plan y hw⟩

/-- `ObjectAggregate ⊑ Object`. -/
theorem objectAggregate_is_object (x : E) (h : ObjectAggregate (L := L) x) : Object (L := L) x :=
  (ObjectAggregate_sub_Object_and_some_hasPart_Object_and_some_isMemberOf_Collection x h).1

/-- `PlanExecution ⊑ Situation` follows from the two definitions and `Plan ⊑ Description`
(DUL also asserts it; this proof does not use that assertion). -/
theorem planExecution_is_situation (x : E) (h : PlanExecution (L := L) x) :
    Situation (L := L) x := by
  obtain ⟨y, hs, hp⟩ := (PlanExecution_def x).1 h
  exact (Situation_def x).2 ⟨y, hs, Plan_sub_Description y hp⟩

/-- No object overlaps a region, in either direction: `overlaps` is symmetric, regions overlap
only regions, regions are abstracts, and abstracts are disjoint from objects. -/
theorem object_never_overlaps_region (o r : E) (ho : Object (L := L) o) (hr : Region (L := L) r) :
    ¬ overlaps (L := L) o r ∧ ¬ overlaps (L := L) r o := by
  have key : overlaps (L := L) r o → False := fun h =>
    Abstract_disj_Object o (Region_sub_Abstract o (Region_sub_only_overlaps_Region r hr o h)) ho
  exact ⟨fun h => key (overlaps_symm o r h), key⟩

/-- Every agent participates in some event. -/
theorem agent_participates (a : E) (h : Agent (L := L) a) :
    ∃ e, Event (L := L) e ∧ hasParticipant (L := L) e a := by
  obtain ⟨e, hp, he⟩ := Object_sub_some_isParticipantIn_Event a (Agent_sub_Object a h)
  exact ⟨e, he, (hasParticipant_inv_isParticipantIn e a).2 hp⟩

/-- Actions are not objects. -/
theorem action_not_object (x : E) (h : Action (L := L) x) : ¬ Object (L := L) x :=
  Event_disj_Object x (Action_sub_Event x h)

/-- `hasComponent` is irreflexive (from asymmetry). -/
theorem hasComponent_irrefl (x : E) : ¬ hasComponent (L := L) x x :=
  fun h => hasComponent_asymm x x h h

/-- Transitivity of `isPartOf` follows from transitivity of `hasPart` and the inverse axiom
(DUL also asserts it). -/
theorem isPartOf_trans' (x y z : E) (h1 : isPartOf (L := L) x y) (h2 : isPartOf (L := L) y z) :
    isPartOf (L := L) x z :=
  (hasPart_inv_isPartOf z x).1
    (hasPart_trans z y x ((hasPart_inv_isPartOf z y).2 h2) ((hasPart_inv_isPartOf y x).2 h1))

end

end DUL
