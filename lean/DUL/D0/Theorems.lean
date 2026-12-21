/-
  DOLCE-Zero over DUL 4.4: entailments (for every model) and the polysemy that d0 is built for
  (d0 classes that cut across DUL's disjoint top categories), shown in the kernel-checked model.
-/
import DUL.D0.Model

namespace DUL.D0
universe u v

section
variable {E : Type u} {L : Type v} [TheoryD0 E L]
open DUL.Signature DUL.D0.SignatureD0 DUL.Taxonomy DUL.D0.TaxonomyD0 DUL.D0.DefinitionsD0

/-- `Task ⊑ d0:Event`, since tasks are event types (one of the HermiT-inferred subsumptions). -/
theorem task_is_d0Event (x : E) (h : Task (L := L) x) : d0_Event (L := L) x :=
  (d0_Event_def x).2 (Or.inr (Task_sub_EventType x h))

/-- `Situation ⊑ d0:Eventuality`. -/
theorem situation_is_eventuality (x : E) (h : Situation (L := L) x) : d0_Eventuality (L := L) x :=
  (d0_Eventuality_def x).2 (Or.inr (Or.inr h))

/-- `d0:System ⊑ d0:CollectiveEntity`. -/
theorem system_is_collectiveEntity (x : E) (h : d0_System (L := L) x) :
    d0_CollectiveEntity (L := L) x :=
  (d0_CollectiveEntity_def x).2 (Or.inr (d0_System_sub_ObjectAggregate_and_atLeast2_hasComponent_Object x h).1)

/-- `d0:CollectiveEntity ⊑ Object`. -/
theorem collectiveEntity_is_object (x : E) (h : d0_CollectiveEntity (L := L) x) :
    Object (L := L) x := by
  rcases (d0_CollectiveEntity_def x).1 h with h | h
  · exact SocialObject_sub_Object x (Collection_sub_SocialObject x h)
  · exact (ObjectAggregate_sub_Object_and_some_hasPart_Object_and_some_isMemberOf_Collection x h).1

/-- Every task is both a d0 activity and a d0 event. -/
theorem task_is_activity_and_event (x : E) (h : Task (L := L) x) :
    d0_Activity (L := L) x ∧ d0_Event (L := L) x :=
  ⟨(d0_Activity_def x).2 (Or.inr h), task_is_d0Event x h⟩

end

end DUL.D0

namespace DUL.D0Model

/-! Polysemy: d0 classes contain elements from DUL categories that DUL declares disjoint.
Each statement is checked in the finite model of DUL 4.4 + d0, so it is consistent with both. -/

theorem eventuality_object : ∃ x, d0_Eventuality x ∧ Object x := by decide +kernel
theorem eventuality_event : ∃ x, d0_Eventuality x ∧ Event x := by decide +kernel
theorem d0event_object : ∃ x, d0_Event x ∧ Object x := by decide +kernel
theorem location_abstract : ∃ x, d0_Location x ∧ Abstract x := by decide +kernel
theorem location_object : ∃ x, d0_Location x ∧ Object x := by decide +kernel
theorem characteristic_abstract : ∃ x, d0_Characteristic x ∧ Abstract x := by decide +kernel
theorem characteristic_quality : ∃ x, d0_Characteristic x ∧ Quality x := by decide +kernel
theorem activity_event : ∃ x, d0_Activity x ∧ Event x := by decide +kernel
theorem activity_object : ∃ x, d0_Activity x ∧ Object x := by decide +kernel
end DUL.D0Model
