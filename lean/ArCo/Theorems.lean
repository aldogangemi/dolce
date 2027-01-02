/-
  What ArCo Core entails, in every model. Hand-written.

  1. Consequences of the published axioms that look unintended. They need no alignment: the hypotheses are
     ArCo Core 2.0 and the OntoPiA axioms it uses, without DUL.
  2. The readings that the alignment to DUL 4.7.1 and d0 1.8 is meant to give, for both versions of Core.
-/
import ArCo.Joint

/-! ## 1. Unintended consequences of the published Core -/

namespace ArCo.Published.Theorems
universe u
variable {E : Type u} [ArCo.Published.TheoryPb E]
open ArCo.OntoPiA.SignatureOp ArCo.Core.SignatureAc
open ArCo.OntoPiA.TaxonomyOp ArCo.OntoPiA.DisjointnessOp ArCo.OntoPiA.DomainRangeOp
open ArCo.Core.TaxonomyAc ArCo.Core.DisjointnessAc ArCo.Core.DomainRangeAc ArCo.Core.PropertyHierarchyAc ArCo.Core.InversesAc
open ArCo.Published.TaxonomyPb ArCo.Published.DomainRangePb ArCo.Published.InversesPb ArCo.Published.ChainsPb

/-- **F1. The next higher rank is symmetric**: if the genus is directly above the species, the species is directly above
the genus. `hasDirectHigherRank` is declared the inverse of itself. -/
theorem F1_direct_rank_symmetric (x y : E) (h : core_hasDirectHigherRank x y) : core_hasDirectHigherRank y x :=
  (core_hasDirectHigherRank_inv_core_hasDirectHigherRank x y).1 h

/-- F1, continued: each of the two taxa has the other as a higher rank. -/
theorem F1_mutual_higher_rank (x y : E) (h : core_hasDirectHigherRank x y) :
    core_hasHigherRank x y ∧ core_hasHigherRank y x :=
  ⟨core_hasDirectHigherRank_sub_core_hasHigherRank x y h,
   core_hasDirectHigherRank_sub_core_hasHigherRank y x (F1_direct_rank_symmetric x y h)⟩

/-- **F2. Whatever has a category is a category**, because domain and range of `isCategoryOf` are exchanged. -/
theorem F2_categorised_is_category (x c : E) (h : core_hasCategory x c) : core_Category x :=
  core_isCategoryOf_range c x ((core_hasCategory_inv_core_isCategoryOf x c).1 h)

/-- F2, continued: no agent has a category. -/
theorem F2_no_agent_has_category (x c : E) (ha : l0_Agent x) (h : core_hasCategory x c) : False :=
  l0_Agent_disj_l0_Concept x ha
    (core_Concept_sub_l0_Concept x (core_Category_sub_core_Concept x (F2_categorised_is_category x c h)))

/-- F2, continued: no event or situation has a category. -/
theorem F2_no_situation_has_category (x c : E) (hs : l0_EventOrSituation x) (h : core_hasCategory x c) : False :=
  l0_Concept_disj_l0_EventOrSituation x
    (core_Concept_sub_l0_Concept x (core_Category_sub_core_Concept x (F2_categorised_is_category x c h))) hs

/-- **F3. Whatever has a type taken from a classification system is a classification**: a vase typed as an amphora
with a thesaurus is the act of classifying. From the chain `hasConcept ∘ isDefinedByClassificationSystem`. -/
theorem F3_typed_is_classification (x t s : E) (h : core_hasType x t) (hs : core_isDefinedByClassificationSystem t s) :
    core_Classification x ∧ core_ClassificationInTime x := by
  have h1 := core_hasClassificationSystem_chain1 x t s (core_hasType_sub_core_hasConcept x t h) hs
  exact ⟨core_hasClassificationSystem_domain x s h1,
    core_ClassificationSystem_sub_only_core_isClassificationSystemOf_core_ClassificationInTime s
      (core_hasClassificationSystem_range x s h1) x
      ((core_hasClassificationSystem_inv_core_isClassificationSystemOf x s).1 h1)⟩

/-- A classification in time is an event or a situation. -/
theorem classificationInTime_is_eventOrSituation (x : E) (h : core_ClassificationInTime x) : l0_EventOrSituation x :=
  core_EventOrSituation_sub_l0_EventOrSituation x (core_EventOrSituationInTime_sub_core_EventOrSituation x
    (core_ClassificationInTime_sub_core_EventOrSituationInTime x h))

/-- F3, continued: no agent has a type taken from a classification system. -/
theorem F3_no_agent_typed_by_system (x t s : E) (ha : l0_Agent x) (h : core_hasType x t)
    (hs : core_isDefinedByClassificationSystem t s) : False :=
  l0_Agent_disj_l0_EventOrSituation x ha
    (classificationInTime_is_eventOrSituation x (F3_typed_is_classification x t s h hs).2)

/-- F3, continued: no agent role has such a type, although authorship attributions are typed in the catalogue records. -/
theorem F3_no_agentRole_typed_by_system (x t s : E) (ha : core_AgentRole x) (h : core_hasType x t)
    (hs : core_isDefinedByClassificationSystem t s) : False :=
  core_AgentRole_disj_core_Classification x ha (F3_typed_is_classification x t s h hs).1

/-- **F4. A classification in time is both an object and an event or situation.** -/
theorem F4_classificationInTime_object_and_situation (x : E) (h : core_ClassificationInTime x) :
    l0_Object x ∧ l0_EventOrSituation x :=
  ⟨core_Classification_sub_l0_Object x (core_ClassificationInTime_sub_core_Classification x h),
   classificationInTime_is_eventOrSituation x h⟩

end ArCo.Published.Theorems

/-! ## 1b. Consequences of the axioms that the proposed fixes leave as they are -/

namespace ArCo.Core.Theorems
universe u
variable {E : Type u} [ArCo.Core.TheoryAc E]
open ArCo.OntoPiA.SignatureOp ArCo.Core.SignatureAc
open ArCo.OntoPiA.TaxonomyOp ArCo.OntoPiA.DomainRangeOp
open ArCo.Core.TaxonomyAc ArCo.Core.DomainRangeAc ArCo.Core.PropertyHierarchyAc

/-- **F6. Every situation of something is time-indexed**: the distinction between `Situation` and
`EventOrSituationInTime` is lost as soon as `hasSituation` is used. -/
theorem F6_situation_of_something_is_in_time (x s : E) (h : core_hasSituation x s) :
    core_EventOrSituationInTime s ∧ ∃ t, ti_hasTemporalEntity s t ∧ ti_TemporalEntity t := by
  have h1 := core_hasEventOrSituationInTime_range x s (core_hasSituation_sub_core_hasEventOrSituationInTime x s h)
  exact ⟨h1, core_EventOrSituationInTime_sub_some_ti_hasTemporalEntity_ti_TemporalEntity s h1⟩

/-- **OntoPiA l0: the last member of a sequence is a sequence**, and so has a last member that is a sequence, and so on. -/
theorem l0_last_member_is_sequence (x y : E) (h : l0_hasLastMember x y) :
    l0_Sequence y ∧ ∃ z, l0_hasLastMember y z ∧ l0_Sequence z := by
  have hy := l0_hasLastMember_range x y h
  obtain ⟨z, hz, _⟩ := (l0_Sequence_sub_exactly1_l0_hasLastMember_l0_Entity y hy).1
  exact ⟨hy, z, hz, l0_hasLastMember_range y z hz⟩

end ArCo.Core.Theorems

/-! ## 2. What the alignment gives -/

namespace ArCo.Align.Theorems
universe u
variable {E : Type u} [ArCo.Align.TheoryAl E]
open DUL.Signature DUL.Taxonomy DUL.PropertyHierarchy DUL.Inverses
open ArCo.OntoPiA.SignatureOp ArCo.Core.SignatureAc
open ArCo.OntoPiA.TaxonomyOp ArCo.OntoPiA.InversesOp ArCo.OntoPiA.PropertyHierarchyOp
open ArCo.Core.TaxonomyAc ArCo.Core.DomainRangeAc ArCo.Core.PropertyHierarchyAc ArCo.Core.InversesAc
open ArCo.Align.TaxonomyAl ArCo.Align.PropertyHierarchyAl ArCo.Align.ChainsAl

/-- **The agent of an agent role has the role**, in the sense of DUL. HermiT 1.4.5 does not derive it (a superproperty of a
property that has a chain); Openllet does. -/
theorem agent_hasRole (x a r : E) (ha : core_hasAgent x a) (hr : core_hasRole x r) : hasRole (L := Framester.Literal) a r :=
  ro_holdsRole_sub_hasRole a r (ro_holdsRole_chain1 a x r
    ((ro_holdsRoleInTime_inv_ro_isRoleInTimeOf a x).2 (core_hasAgent_sub_ro_isRoleInTimeOf x a ha))
    (core_hasRole_sub_ro_withRole x r hr))

/-- **An agent role is a D&S situation** whose setting includes the work, the agent, the role and the time. -/
theorem agentRole_setting (x w a r t : E) (hw : core_hasAgentRole w x) (ha : core_hasAgent x a) (hr : core_hasRole x r)
    (ht : ti_atTime x t) :
    TimeIndexedRelation (L := Framester.Literal) x ∧ isSettingFor (L := Framester.Literal) x w ∧
    includesAgent (L := Framester.Literal) x a ∧ isSettingFor (L := Framester.Literal) x r ∧
    includesTime (L := Framester.Literal) x t := by
  have hi := core_AgentRole_sub_core_EventOrSituationInTime x (core_hasAgent_domain x a ha)
  exact ⟨core_EventOrSituationInTime_sub_TimeIndexedRelation x hi,
    (hasSetting_inv_isSettingFor w x).1 (core_hasAgentRole_sub_hasSetting w x hw),
    ro_isRoleInTimeOf_sub_includesAgent x a (core_hasAgent_sub_ro_isRoleInTimeOf x a ha),
    ro_withRole_sub_isSettingFor x r (core_hasRole_sub_ro_withRole x r hr),
    includesTime_chain1 x x t (core_EventOrSituationInTime_sub_self_ad_isSituationInTimeSelf x hi)
      (ti_atTime_sub_ti_hasTemporalEntity x t ht)⟩

/-- **What is classified in time is classified by the concept**: a specimen identified as a species is classified by it. -/
theorem classified_in_time (s c t : E) (h : core_isClassificationInTimeOf c s) (ht : core_hasConcept c t) :
    isClassifiedBy (L := Framester.Literal) s t :=
  isClassifiedBy_chain2 s c t ((core_hasClassificationInTime_inv_core_isClassificationInTimeOf s c).2 h) ht

/-- Each event or situation in time has a time in its setting. -/
theorem inTime_includes_time (x : E) (h : core_EventOrSituationInTime x) :
    ∃ t, includesTime (L := Framester.Literal) x t ∧ TimeInterval (L := Framester.Literal) t := by
  obtain ⟨t, h1, h2⟩ := core_EventOrSituationInTime_sub_some_ti_hasTemporalEntity_ti_TemporalEntity x h
  exact ⟨t, includesTime_chain1 x x t (core_EventOrSituationInTime_sub_self_ad_isSituationInTimeSelf x h) h1,
    ti_TemporalEntity_sub_TimeInterval t h2⟩

end ArCo.Align.Theorems

/-! ## 3. Why an agent role is not put under `dul:Classification` -/

namespace ArCo.Proposed.Theorems
universe u
variable {E : Type u} [ArCo.Proposed.AlignedWithKeys E]
open DUL.Signature DUL.Keys
open ArCo.OntoPiA.SignatureOp ArCo.Core.SignatureAc ArCo.Core.TaxonomyAc ArCo.Core.DomainRangeAc
open ArCo.OntoPiA.PropertyHierarchyOp ArCo.Align.TaxonomyAl ArCo.Align.ChainsAl

/-- **Rejected alternative.** If agent roles were classifications of the agent by the role, DUL's key for `Classification`
(entity, concept, time) would identify the two authorships of a painter who made two paintings in the same year. The
independence file has a model where they differ. -/
theorem agentRole_as_classification_collapses
    (hC : ∀ x : E, core_AgentRole x → Classification (L := Framester.Literal) x)
    (hE : ∀ x a : E, core_hasAgent x a → includesEntity (L := Framester.Literal) x a)
    (hR : ∀ x r : E, core_hasRole x r → includesConcept (L := Framester.Literal) x r)
    (x y a r t : E) (ax : core_hasAgent x a) (ay : core_hasAgent y a) (rx : core_hasRole x r) (ry : core_hasRole y r)
    (tx : ti_atTime x t) (ty : ti_atTime y t) : x = y := by
  have time : ∀ z : E, core_hasAgent z a → ti_atTime z t → includesTime (L := Framester.Literal) z t := fun z hz h =>
    includesTime_chain1 z z t (core_EventOrSituationInTime_sub_self_ad_isSituationInTimeSelf z
      (core_AgentRole_sub_core_EventOrSituationInTime z (core_hasAgent_domain z a hz))) (ti_atTime_sub_ti_hasTemporalEntity z t h)
  exact Classification_key x y a r t (hC x (core_hasAgent_domain x a ax)) (hC y (core_hasAgent_domain y a ay))
    (hE x a ax) (hE y a ay) (hR x r rx) (hR y r ry) (time x ax tx) (time y ay ty)

end ArCo.Proposed.Theorems
