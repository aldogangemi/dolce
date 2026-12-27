/-
  What the Core Legal Ontology entails, in every model (over DUL 4.6). Hand-written.
-/
import CLO.Joint

namespace CLO.Theorems
universe u v

section Core
variable {E : Type u} {L : Type v} [CLO.Core.TheoryCl E L]
open DUL.Signature DUL.Taxonomy DUL.Definitions DUL.Disjointness DUL.DomainRange DUL.PropertyHierarchy DUL.Inverses
open CLO.Core.SignatureCl CLO.Core.TaxonomyCl CLO.Core.DefinitionsCl CLO.Core.DisjointnessCl

/-! ### Norms -/

/-- A regulative norm that defines a legal concept is constitutive as well (as the comments say since 8.3). -/
theorem regulative_defining_is_constitutive (n c : E) (hn : clo_RegulativeNorm (L := L) n)
    (hd : defines (L := L) n c) (hc : clo_LegalConcept (L := L) c) : clo_ConstitutiveNorm (L := L) n :=
  (clo_ConstitutiveNorm_def n).2 ⟨clo_RegulativeNorm_sub_clo_LegalNorm n hn, .inl ⟨c, hd, hc⟩⟩

/-- **Written law only.** Every legal norm is expressed by a legal text that a legal document realizes. -/
theorem norm_has_document (n : E) (hn : clo_LegalNorm (L := L) n) :
    ∃ t d, isExpressedBy (L := L) n t ∧ clo_LegalText (L := L) t ∧ isRealizedBy (L := L) t d ∧ clo_LegalDocument (L := L) d := by
  obtain ⟨t, h1, h2⟩ := clo_LegalNorm_sub_some_isExpressedBy_clo_LegalText n hn
  obtain ⟨d, h3, h4⟩ := clo_LegalText_sub_some_isRealizedBy_clo_LegalDocument t h2
  exact ⟨t, d, h1, h2, h3, h4⟩

/-- So a description that no legal text expresses is not a legal norm. -/
theorem unwritten_not_norm (n : E) (h : ∀ t : E, isExpressedBy (L := L) n t → ¬ clo_LegalText (L := L) t) :
    ¬ clo_LegalNorm (L := L) n := fun hn =>
  let ⟨t, h1, h2⟩ := clo_LegalNorm_sub_some_isExpressedBy_clo_LegalText n hn
  h t h1 h2

/-- A judgment procedure exists only together with a legal case. -/
theorem procedure_has_case (p : E) (hp : clo_JudgmentProcedure (L := L) p) : ∃ c : E, clo_LegalCase (L := L) c :=
  let ⟨_, _, _, c, _, hc⟩ := clo_JudgmentProcedure_sub_some_describes_Description_and_some_isSatisfiedBy_clo_LegalCase p hp
  ⟨c, hc⟩

/-- The norm that introduces a legally constructed institution is a legal definition. -/
theorem institution_by_definition (i : E) (hi : clo_LegallyConstructedInstitution (L := L) i) :
    ∃ n, isIntroducedBy (L := L) i n ∧ clo_LegalDefinition (L := L) n := by
  obtain ⟨n, h1, h2⟩ := clo_LegallyConstructedInstitution_sub_some_isIntroducedBy_clo_ConstitutiveNorm i hi
  exact ⟨n, h1, (clo_LegalDefinition_def n).2 ⟨h2, .inl ⟨i, (introduces_inv_isIntroducedBy n i).2 h1,
    Organization_sub_SocialAgent i (clo_LegallyConstructedInstitution_sub_Organization i hi)⟩⟩⟩

/-! ### Two redundant axioms -/

/-- `LegalConcept ⊑ ∃isConceptUsedIn.LegalNorm` follows from `LegalConcept ⊑ ∃isDefinedIn.ConstitutiveNorm`. -/
theorem concept_used_redundant (c : E) (hc : clo_LegalConcept (L := L) c) :
    ∃ n, isConceptUsedIn (L := L) c n ∧ clo_LegalNorm (L := L) n :=
  let ⟨n, h1, h2⟩ := clo_LegalConcept_sub_some_isDefinedIn_clo_ConstitutiveNorm c hc
  ⟨n, isDefinedIn_sub_isConceptUsedIn c n h1, clo_ConstitutiveNorm_sub_clo_LegalNorm n h2⟩

/-- `LegalRole ⊑ ∃isDefinedIn.LegalDefinition` follows from the axiom on legal concepts and the definition
of `LegalDefinition`. -/
theorem role_defined_redundant (r : E) (hr : clo_LegalRole (L := L) r) :
    ∃ n, isDefinedIn (L := L) r n ∧ clo_LegalDefinition (L := L) n := by
  obtain ⟨n, h1, h2⟩ := clo_LegalConcept_sub_some_isDefinedIn_clo_ConstitutiveNorm r (clo_LegalRole_sub_clo_LegalConcept r hr)
  exact ⟨n, h1, (clo_LegalDefinition_def n).2 ⟨h2, .inr ⟨r, (defines_inv_isDefinedIn n r).2 h1, hr⟩⟩⟩

/-! ### Roles, assets, subjects -/

/-- A role that nobody and nothing plays is an `AgentRole`, because the definition is a universal restriction. -/
theorem unplayed_role_is_agentRole (r : E) (hr : Role (L := L) r) (h : ∀ y : E, ¬ isRoleOf (L := L) r y) :
    clo_AgentRole (L := L) r := (clo_AgentRole_def r).2 ⟨hr, fun y hy => absurd hy (h y)⟩

/-- So a legal asset cannot be unplayed, nor played by agents only: something that is not an agent plays it. -/
theorem asset_needs_nonagent (r : E) (hr : clo_LegalAsset (L := L) r) : ¬ ∀ y : E, isRoleOf (L := L) r y → Agent (L := L) y :=
  fun h => clo_AgentRole_disj_clo_LegalAsset r
    ((clo_AgentRole_def r).2 ⟨clo_LegalRole_sub_Role r (clo_LegalAsset_sub_clo_LegalRole r hr), h⟩) hr

/-- Legal functions and legal assets are disjoint. -/
theorem function_not_asset (r : E) (hf : clo_LegalFunction (L := L) r) (ha : clo_LegalAsset (L := L) r) : False :=
  clo_AgentRole_disj_clo_LegalAsset r (clo_LegalFunction_sub_clo_AgentRole r hf) ha

/-- Whoever has (`hasRole`) a legal function is a legal subject. -/
theorem function_player_is_subject (x r : E) (hr : clo_LegalFunction (L := L) r) (h : hasRole (L := L) x r) :
    clo_LegalSubject (L := L) x :=
  clo_LegalFunction_sub_only_isRoleOf_clo_LegalSubject r hr x ((hasRole_inv_isRoleOf x r).1 h)

/-- A human legal subject and a social one: every legal subject is one or the other. -/
theorem subject_cases (x : E) (h : clo_LegalSubject (L := L) x) :
    NaturalPerson (L := L) x ∨ (SocialAgent (L := L) x ∧ ∃ d, isIntroducedBy (L := L) x d ∧ clo_LegalDefinition (L := L) d) :=
  (clo_LegalSubject_sub_NaturalPerson_or_SocialAgent x h).imp id fun s =>
    ⟨s, clo_LegalSubject_and_SocialAgent_sub_some_isIntroducedBy_clo_LegalDefinition x ⟨h, s⟩⟩

/-! ### Cognitive facts -/

/-- **Situations as objects.** `includesObject` has range `Object`, so the will evidence that an intentionality
evidence includes is a DUL `Object` besides being a `Situation`. -/
theorem included_will_is_object (i : E) (hi : clo_IntentionalityEvidence (L := L) i) :
    ∃ w : E, clo_WillEvidence (L := L) w ∧ Situation (L := L) w ∧ Object (L := L) w :=
  let ⟨w, h1, h2⟩ := clo_IntentionalityEvidence_sub_some_includesObject_clo_WillEvidence i hi
  ⟨w, h2, clo_LegalFact_sub_Situation w (clo_LegalCognitiveFact_sub_clo_LegalFact w
    (clo_WillEvidence_sub_clo_LegalCognitiveFact w h2)), includesObject_range i w h1⟩

/-- The same holds for the consciousness evidence that a will evidence includes. -/
theorem included_consciousness_is_object (w : E) (hw : clo_WillEvidence (L := L) w) :
    ∃ c : E, clo_ConsciousnessEvidence (L := L) c ∧ Object (L := L) c :=
  let ⟨c, h1, h2⟩ := clo_WillEvidence_sub_some_includesObject_clo_ConsciousnessEvidence w hw
  ⟨c, h2, includesObject_range w c h1⟩

/-- The chain behind a legal transaction: intentionality, will, consciousness, and a rational legal subject. -/
theorem transaction_chain (t : E) (ht : clo_LegalTransaction (L := L) t) :
    ∃ i w c a, hasComponent (L := L) t i ∧ clo_IntentionalityEvidence (L := L) i ∧ includesObject (L := L) i w ∧
      clo_WillEvidence (L := L) w ∧ includesObject (L := L) w c ∧ clo_ConsciousnessEvidence (L := L) c ∧
      includesAgent (L := L) c a ∧ clo_RationalAgent (L := L) a ∧ clo_LegalSubject (L := L) a := by
  obtain ⟨i, h1, h2⟩ := clo_LegalTransaction_sub_some_hasComponent_clo_IntentionalityEvidence t ht
  obtain ⟨w, h3, h4⟩ := clo_IntentionalityEvidence_sub_some_includesObject_clo_WillEvidence i h2
  obtain ⟨c, h5, h6⟩ := clo_WillEvidence_sub_some_includesObject_clo_ConsciousnessEvidence w h4
  obtain ⟨a, h7, h8, h9⟩ := clo_ConsciousnessEvidence_sub_some_includesAgent_clo_RationalAgent_and_clo_LegalSubject c h6
  exact ⟨i, w, c, a, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

end Core

section Positions
variable {E : Type u} {L : Type v} [CLO.Positions.TheoryNp E L]
open DUL.Signature DUL.Disjointness DUL.DomainRange DUL.Taxonomy
open CLO.Core.SignatureCl CLO.Positions.SignatureNp CLO.Positions.PropertyHierarchyNp CLO.Positions.DomainRangeNp

/-- **Agents hold no positions.** The declared domain is `AgentRole ⊔ SocialAgent`, but every position is a
`hasTask`, whose domain is `Role`, and concepts are disjoint from social agents. Only roles are left. -/
theorem positions_only_of_roles (a t : E) (h : np_hasLegalAttitudeTowards (L := L) a t) : clo_AgentRole (L := L) a :=
  (np_hasLegalAttitudeTowards_domain a t h).elim id fun s =>
    (Concept_disj_SocialAgent a (Role_sub_Concept a
      (hasTask_domain a t (np_hasLegalAttitudeTowards_sub_hasTask a t h))) s).elim

/-- In particular no social agent has a right, or any other position. -/
theorem socialAgent_no_position (a t : E) (hs : SocialAgent (L := L) a) : ¬ np_hasLegalAttitudeTowards (L := L) a t :=
  fun h => Concept_disj_SocialAgent a (Role_sub_Concept a
    (hasTask_domain a t (np_hasLegalAttitudeTowards_sub_hasTask a t h))) hs

end Positions
end CLO.Theorems
