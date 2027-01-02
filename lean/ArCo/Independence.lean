/-
  What ArCo Core with the proposed fixes, aligned to DUL 4.7.1 and d0 1.8, does *not* entail: each statement is refuted in
  the finite model `ArCo.Proposed.Model` by named elements. The axioms are those of `ArCo.Proposed.AlignedWithKeys`.
  Hand-written.
-/
import ArCo.Proposed.Scenario

namespace ArCo.Proposed.Independence
open ArCo.Proposed.Model ArCo.Proposed.Scenario

/-- Two authorships of the same person, in the same role and the same year, stay distinct. -/
theorem two_authorships :
    core_AgentRole rossi_author_annunciation ∧ core_AgentRole rossi_author_nativity ∧
    core_hasAgent rossi_author_annunciation rossi ∧ core_hasAgent rossi_author_nativity rossi ∧
    core_hasRole rossi_author_annunciation author ∧ core_hasRole rossi_author_nativity author ∧
    ti_atTime rossi_author_annunciation year_1500 ∧ ti_atTime rossi_author_nativity year_1500 ∧
    rossi_author_annunciation ≠ rossi_author_nativity := by decide +kernel

/-- F1 is gone: the genus is directly above the species, and not the other way round. -/
theorem F1_gone : core_hasDirectHigherRank species genus ∧ ¬ core_hasHigherRank genus species := by decide +kernel

/-- F2 is gone: a vase has a category and is not one. -/
theorem F2_gone : core_hasCategory vase ceramics ∧ ¬ core_Category vase := by decide +kernel

/-- F2 is gone: an agent can have a category, which the published axioms refuse. -/
theorem F2_agent_with_category : l0_Agent restorer ∧ core_hasCategory restorer ceramics := by decide +kernel

/-- F3 is gone: a vase has a type defined by a classification system and is not a classification. -/
theorem F3_gone : core_hasType vase amphora ∧ core_isDefinedByClassificationSystem amphora thesaurus ∧
    ¬ core_Classification vase := by decide +kernel

/-- F3 is gone: an agent can have a type defined by a classification system. -/
theorem F3_typed_agent : l0_Agent restorer ∧ core_hasType restorer profession ∧
    core_isDefinedByClassificationSystem profession thesaurus := by decide +kernel

/-- An event or situation in time can be a DUL event and a DUL situation: the alignment does not force a choice. -/
theorem purchase_event_and_situation : core_EventOrSituationInTime purchase ∧ Event purchase ∧ Situation purchase := by
  decide +kernel

/-- A physical place, with something located in it, need not be a location in the sense of ArCo. (With the old equivalence
between the two `hasLocation` it had to be.) -/
theorem place_not_location : hasLocation bare_object bare_place ∧ ¬ core_Location bare_place := by decide +kernel

/-- An agent role is not one of DUL's classifications. -/
theorem agentRole_not_classification : ¬ Classification rossi_author_annunciation := by decide +kernel

end ArCo.Proposed.Independence
