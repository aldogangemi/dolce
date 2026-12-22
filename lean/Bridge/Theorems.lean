/-
  Consequences of the DUL+d0 ↔ DOLCE bridge (`../DUL-DOLCE-bridge.ttl`), proved in Lean.
-/

import Bridge.Axioms
import DUL.Attribution

namespace Bridge.Theorems

universe u v
variable {E : Type u} {L : Type v} [Bridge.TheoryBr E L]

open DUL DOLCE.Basic DOLCE.NaryRel DOLCE.Epistemic Bridge
open DUL.Signature DUL.D0.SignatureD0 DOLCE.Basic.SignatureDb DOLCE.NaryRel.SignatureDn DOLCE.Epistemic.SignatureDe

/-- **T1.** DOLCE's reified participation yields DUL participation: every endurant participates,
in the sense of DUL, in a perdurant, through the chain
`tempParticipationParticipant⁻ ∘ tempParticipationPerdurant ⊑ isParticipantIn`. (DUL also states
`Object ⊑ ∃isParticipantIn.Event` directly; this shows the DOLCE reification produces such a
witness, and that the witness is a DUL event.) -/
theorem T1_endurant_participates (x : E) (hx : db_Endurant x) :
    ∃ r e, dn_RRelTempParticipation r ∧ dn_tempParticipationParticipant r x ∧
      dn_tempParticipationPerdurant r e ∧ isParticipantIn x e ∧ Event e := by
  obtain ⟨r, hrx, hr⟩ :=
    TaxonomyDn.db_Endurant_sub_some_inv_dn_tempParticipationParticipant_dn_RRelTempParticipation x hx
  obtain ⟨e, hre, he⟩ := TaxonomyDn.dn_RRelTempParticipation_sub_some_dn_tempParticipationPerdurant_db_Perdurant r hr
  exact ⟨r, e, hr, hrx, hre, ChainsBr.isParticipantIn_chain1 x r e hrx hre,
    (DefinitionsBr.db_Perdurant_def e).mp he⟩

/-- **T2 (a friction that the bridge does entail).** In DUL every concept that classifies an
object is a `Role` (`Object ⊑ ∀isClassifiedBy.Role`). Through `de:constantClassification ⊑
classifies` and `db:Endurant ≡ Object`, every DOLCE-epistemic concept that constantly classifies
anything is a DUL role. Kind-like concepts ("Cat") become roles: DUL's reading of
classification of objects is more specific than DOLCE-epistemic's. -/
theorem T2_classifying_concept_is_role (c y : E) (h : de_constantClassification c y) : Role c := by
  have hy : Object y := (DefinitionsBr.db_Endurant_def_2 y).mp (DomainRangeDe.de_constantClassification_range c y h)
  exact Taxonomy.Object_sub_only_isClassifiedBy_Role y hy c
    ((Inverses.classifies_inv_isClassifiedBy c y).mp (PropertyHierarchyBr.de_constantClassification_sub_classifies c y h))

/-- **T3.** Every DOLCE reified relationship is a DUL situation, hence satisfies some DUL
description: the bridge commits DOLCE's reifications to DUL's descriptive (D&S) reading. -/
theorem T3_reified_relationship_satisfies (x : E) (h : dn_ReifiedRelationship x) :
    ∃ d, satisfies x d ∧ Description d :=
  (Definitions.Situation_def x).mp (TaxonomyBr.dn_ReifiedRelationship_sub_Situation x h)

/-- **T4.** Hence DUL situations and DOLCE particulars must be told apart: whatever is a reified
relationship is a situation that is not an endurant, perdurant, quality or other particular. -/
theorem T4_reified_not_object (x : E) (h : dn_ReifiedRelationship x) : Situation x ∧ ¬ Object x :=
  ⟨TaxonomyBr.dn_ReifiedRelationship_sub_Situation x h, fun ho =>
    DisjointnessDn.db_Particular_disj_dn_ReifiedRelationship x
      (TaxonomyDb.db_Endurant_sub_db_Particular x ((DefinitionsBr.db_Endurant_def_2 x).mpr ho)) h⟩

/-- **T5.** DOLCE's temporalised reified relationships are DUL time-indexed relations: they are
situations (bridge) with a time interval as setting, via `dn:rRelTime ⊑ includesTime`. -/
theorem T5_temporalised_is_time_indexed (x : E) (h : dn_ReifiedTemporalisedRelationship x) :
    TimeIndexedRelation x := by
  obtain ⟨t, hxt, ht⟩ := TaxonomyDn.dn_ReifiedTemporalisedRelationship_sub_some_dn_rRelTime_db_TimeInterval x h
  refine (Definitions.TimeIndexedRelation_def x).mpr ⟨?_, t, ?_, (DefinitionsBr.db_TimeInterval_def t).mp ht⟩
  · exact TaxonomyBr.dn_ReifiedRelationship_sub_Situation x
      (TaxonomyDn.dn_ReifiedTemporalisedRelationship_sub_dn_ReifiedRelationship x h)
  · exact PropertyHierarchy.includesEntity_sub_isSettingFor x t
      (PropertyHierarchy.includesTime_sub_includesEntity x t (PropertyHierarchyBr.dn_rRelTime_sub_includesTime x t hxt))

/-- **T6.** DOLCE's temporal location needs no mapping of its own: `db:temporallyLocatedAt ⊑
db:presentAt ⊑ isObservableAt`. -/
theorem T6_temporallyLocatedAt_observable (x t : E) (h : db_temporallyLocatedAt x t) : isObservableAt x t :=
  PropertyHierarchyBr.db_presentAt_sub_isObservableAt x t (PropertyHierarchyDb.db_temporallyLocatedAt_sub_db_presentAt x t h)

/-- **T7.** DOLCE-epistemic contents are DUL abstracts, through `db:Abstract ≡ Abstract`; no
mapping is needed (and none to `InformationEntity` is possible, see F3). -/
theorem T7_content_abstract (x : E) (h : de_Content x) : Abstract x :=
  (DefinitionsBr.db_Abstract_def x).mp (TaxonomyDe.de_Content_sub_db_Abstract x h)

/-- **T8.** A DOLCE time-indexed quale is a DUL dimensional attribution of the region to the
quality, at a time, and it is a time-indexed relation. -/
theorem T8_quale_is_attribution (x : E) (h : dn_RRelTempQuale x) :
    DimensionalAttribution x ∧ TimeIndexedRelation x ∧
      ∃ q r, includesEntity x q ∧ includesAttribute x r ∧ hasRegion q r := by
  obtain ⟨q, hq, _⟩ := TaxonomyDn.dn_RRelTempQuale_sub_some_dn_tempQualeQuality_db_AbstractQuality_or_db_PhysicalQuality x h
  obtain ⟨r, hr, _⟩ := TaxonomyDn.dn_RRelTempQuale_sub_some_dn_tempQualeRegion_db_AbstractRegion_or_db_PhysicalRegion x h
  exact ⟨TaxonomyBr.dn_RRelTempQuale_sub_DimensionalAttribution x h,
    T5_temporalised_is_time_indexed x (TaxonomyDn.dn_RRelTempQuale_sub_dn_ReifiedTemporalisedRelationship x h),
    q, r, PropertyHierarchyBr.dn_tempQualeQuality_sub_includesEntity x q hq,
    PropertyHierarchyBr.dn_tempQualeRegion_sub_includesAttribute x r hr,
    ChainsBr.hasRegion_chain1 q x r hq hr⟩

end Bridge.Theorems

namespace Bridge.Theorems

section Keys
universe u' v'
variable {E : Type u'} {L : Type v'} [Bridge.TheoryWithKeysBr E L]
open DUL DOLCE.Basic DOLCE.NaryRel DOLCE.Epistemic Bridge
open DUL.Signature DUL.D0.SignatureD0 DOLCE.Basic.SignatureDb DOLCE.NaryRel.SignatureDn DOLCE.Epistemic.SignatureDe

/-- **F6 (Attribution key).** With the keys read first-order, the bridge inherits the collapse of
`DUL.Attribution.attribution_key_collapse`: two DOLCE quale reifications with the same region at
the same time are the same reification, so two distinct qualities can never have the same region
at the same time (two roses cannot be the same red at t). -/
theorem F6_same_quale_same_quality (a b q₁ q₂ r t : E)
    (ha : dn_RRelTempQuale a) (hb : dn_RRelTempQuale b)
    (hq₁ : dn_tempQualeQuality a q₁) (hq₂ : dn_tempQualeQuality b q₂)
    (hra : dn_tempQualeRegion a r) (hrb : dn_tempQualeRegion b r)
    (hta : dn_rRelTime a t) (htb : dn_rRelTime b t) : q₁ = q₂ := by
  have hab : a = b := DUL.Attribution.attribution_key_collapse (L := L) a b r t
    (Taxonomy.DimensionalAttribution_sub_Attribution a (TaxonomyBr.dn_RRelTempQuale_sub_DimensionalAttribution a ha))
    (Taxonomy.DimensionalAttribution_sub_Attribution b (TaxonomyBr.dn_RRelTempQuale_sub_DimensionalAttribution b hb))
    (PropertyHierarchyBr.dn_tempQualeRegion_sub_includesAttribute a r hra)
    (PropertyHierarchyBr.dn_tempQualeRegion_sub_includesAttribute b r hrb)
    (PropertyHierarchyBr.dn_rRelTime_sub_includesTime a t hta)
    (PropertyHierarchyBr.dn_rRelTime_sub_includesTime b t htb)
    (fun x y h => PropertyHierarchy.includesTime_sub_includesEntity x y h)
  subst hab
  exact PropertyCharacteristicsDn.dn_tempQualeQuality_func a q₁ q₂ hq₁ hq₂

end Keys

end Bridge.Theorems
