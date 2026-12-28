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

/-- So a description that no legal text expresses, such as an unwritten custom, is not a legal norm. Since 8.7 it can
be a `SocialNorm` (`Independence.custom_is_social_norm`). -/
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

/-- A norm that defines a legal status is a legal definition, hence constitutive (8.7). -/
theorem status_norm_is_definition (n s : E) (hn : clo_LegalNorm (L := L) n) (h : defines (L := L) n s) (hs : clo_LegalStatus (L := L) s) :
    clo_LegalDefinition (L := L) n ∧ clo_ConstitutiveNorm (L := L) n :=
  have hr := clo_LegalStatus_sub_clo_LegalRole s hs
  have hc := (clo_ConstitutiveNorm_def n).2 ⟨hn, .inl ⟨s, h, clo_LegalRole_sub_clo_LegalConcept s hr⟩⟩
  ⟨(clo_LegalDefinition_def n).2 ⟨hc, .inr ⟨s, h, hr⟩⟩, hc⟩

/-- Every legal text has a status that some legal definition defines (8.7). -/
theorem text_has_defined_status (t : E) (ht : clo_LegalText (L := L) t) :
    ∃ s, hasRole (L := L) t s ∧ clo_LegalStatus (L := L) s ∧ ∃ d, defines (L := L) d s ∧ clo_LegalDefinition (L := L) d := by
  obtain ⟨s, h1, h2⟩ := clo_LegalText_sub_some_hasRole_clo_LegalStatus t ht
  obtain ⟨d, h3, h4⟩ := clo_LegalRole_sub_some_isDefinedIn_clo_LegalDefinition s (clo_LegalStatus_sub_clo_LegalRole s h2)
  exact ⟨s, h1, h2, d, (defines_inv_isDefinedIn d s).2 h3, h4⟩

/-! ### Circumstances and facts -/

/-- Extenuating and aggravating circumstances both have a crime as setting (8.7). -/
theorem circumstance_has_crime (c : E) (h : clo_ExtenuatingCircumstance (L := L) c ∨ clo_AggravatingCircumstance (L := L) c) :
    ∃ s, hasSetting (L := L) c s ∧ clo_Crime (L := L) s :=
  h.elim (clo_ExtenuatingCircumstance_sub_some_hasSetting_clo_Crime c) (clo_AggravatingCircumstance_sub_some_hasSetting_clo_Crime c)

/-- No legal act is a natural legal fact (8.7). -/
theorem act_not_natural (f : E) (h : clo_LegalAct (L := L) f) : ¬ clo_NaturalLegalFact (L := L) f :=
  clo_HumanLegalFact_disj_clo_NaturalLegalFact f (clo_LegalAct_sub_clo_HumanLegalFact f h)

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

/-- The chain behind a legal transaction: intentionality, will, consciousness, and a rational legal subject. -/
theorem transaction_chain (t : E) (ht : clo_LegalTransaction (L := L) t) :
    ∃ i w c a, hasComponent (L := L) t i ∧ clo_IntentionalityEvidence (L := L) i ∧ isSettingFor (L := L) i w ∧
      clo_WillEvidence (L := L) w ∧ isSettingFor (L := L) w c ∧ clo_ConsciousnessEvidence (L := L) c ∧
      includesAgent (L := L) c a ∧ clo_RationalAgent (L := L) a ∧ clo_LegalSubject (L := L) a := by
  obtain ⟨i, h1, h2⟩ := clo_LegalTransaction_sub_some_hasComponent_clo_IntentionalityEvidence t ht
  obtain ⟨w, h3, h4⟩ := clo_IntentionalityEvidence_sub_some_isSettingFor_clo_WillEvidence i h2
  obtain ⟨c, h5, h6⟩ := clo_WillEvidence_sub_some_isSettingFor_clo_ConsciousnessEvidence w h4
  obtain ⟨a, h7, h8, h9⟩ := clo_ConsciousnessEvidence_sub_some_includesAgent_clo_RationalAgent_and_clo_LegalSubject c h6
  exact ⟨i, w, c, a, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

end Core

section Positions
variable {E : Type u} {L : Type v} [CLO.Positions.TheoryNp E L]
open DUL.Signature DUL.Disjointness DUL.DomainRange DUL.Taxonomy DUL.PropertyHierarchy DUL.Inverses
open CLO.Core.SignatureCl CLO.Core.TaxonomyCl CLO.Positions.SignatureNp CLO.Positions.TaxonomyNp
  CLO.Positions.PropertyHierarchyNp CLO.Positions.DomainRangeNp CLO.Positions.InversesNp CLO.Positions.ChainsNp

/-! ### Roles have attitudes and are assigned positions; legal subjects hold them -/

/-- No agent of the social kind has an attitude towards a task: only roles have. -/
theorem socialAgent_no_attitude (a t : E) (hs : SocialAgent (L := L) a) : ¬ np_hasLegalAttitudeTowards (L := L) a t :=
  fun h => Concept_disj_SocialAgent a (Role_sub_Concept a (clo_LegalRole_sub_Role a (np_hasLegalAttitudeTowards_domain a t h))) hs

/-- Whatever a role with a position classifies holds that position, and is a legal subject. -/
theorem classified_holds (x r p : E) (h : isClassifiedBy (L := L) x r) (hp : np_isAssignedPosition (L := L) r p) :
    np_holdsPosition (L := L) x p ∧ clo_LegalSubject (L := L) x :=
  have hh := np_holdsPosition_chain1 x r p h hp
  ⟨hh, np_holdsPosition_domain x p hh⟩

theorem assigned_Right (r t p : E) (h : np_hasRightTowards (L := L) r t) (hd : defines (L := L) p t) (hp : np_Right (L := L) p) :
    np_isAssignedPosition (L := L) r p :=
  np_isAssignedPosition_chain9 r t p p h ((defines_inv_isDefinedIn p t).1 hd) (np_Right_sub_self_np_isRightSelf p hp)
theorem assigned_Duty (r t p : E) (h : np_hasDutyTowards (L := L) r t) (hd : defines (L := L) p t) (hp : np_Duty (L := L) p) :
    np_isAssignedPosition (L := L) r p :=
  np_isAssignedPosition_chain2 r t p p h ((defines_inv_isDefinedIn p t).1 hd) (np_Duty_sub_self_np_isDutySelf p hp)
theorem assigned_Privilege (r t p : E) (h : np_hasPrivilegeTowards (L := L) r t) (hd : defines (L := L) p t) (hp : np_Privilege (L := L) p) :
    np_isAssignedPosition (L := L) r p :=
  np_isAssignedPosition_chain8 r t p p h ((defines_inv_isDefinedIn p t).1 hd) (np_Privilege_sub_self_np_isPrivilegeSelf p hp)
theorem assigned_NonRight (r t p : E) (h : np_hasNonRightTowards (L := L) r t) (hd : defines (L := L) p t) (hp : np_NonRight (L := L) p) :
    np_isAssignedPosition (L := L) r p :=
  np_isAssignedPosition_chain5 r t p p h ((defines_inv_isDefinedIn p t).1 hd) (np_NonRight_sub_self_np_isNonRightSelf p hp)
theorem assigned_Power (r t p : E) (h : np_hasPowerTowards (L := L) r t) (hd : defines (L := L) p t) (hp : np_Power (L := L) p) :
    np_isAssignedPosition (L := L) r p :=
  np_isAssignedPosition_chain7 r t p p h ((defines_inv_isDefinedIn p t).1 hd) (np_Power_sub_self_np_isPowerSelf p hp)
theorem assigned_Liability (r t p : E) (h : np_hasLiabilityTowards (L := L) r t) (hd : defines (L := L) p t) (hp : np_Liability (L := L) p) :
    np_isAssignedPosition (L := L) r p :=
  np_isAssignedPosition_chain4 r t p p h ((defines_inv_isDefinedIn p t).1 hd) (np_Liability_sub_self_np_isLiabilitySelf p hp)
theorem assigned_Immunity (r t p : E) (h : np_hasImmunityTowards (L := L) r t) (hd : defines (L := L) p t) (hp : np_Immunity (L := L) p) :
    np_isAssignedPosition (L := L) r p :=
  np_isAssignedPosition_chain3 r t p p h ((defines_inv_isDefinedIn p t).1 hd) (np_Immunity_sub_self_np_isImmunitySelf p hp)
theorem assigned_Disability (r t p : E) (h : np_hasDisabilityTowards (L := L) r t) (hd : defines (L := L) p t) (hp : np_Disability (L := L) p) :
    np_isAssignedPosition (L := L) r p :=
  np_isAssignedPosition_chain1 r t p p h ((defines_inv_isDefinedIn p t).1 hd) (np_Disability_sub_self_np_isDisabilitySelf p hp)
theorem assigned_Obligation (r t p : E) (h : np_hasObligationTowards (L := L) r t) (hd : defines (L := L) p t) (hp : np_Obligation (L := L) p) :
    np_isAssignedPosition (L := L) r p :=
  np_isAssignedPosition_chain6 r t p p h ((defines_inv_isDefinedIn p t).1 hd) (np_Obligation_sub_self_np_isObligationSelf p hp)

/-! Every position is assigned to some legal function. -/
theorem function_of_Right (p : E) (hp : np_Right (L := L) p) :
    ∃ r, clo_LegalFunction (L := L) r ∧ np_isAssignedPosition (L := L) r p :=
  let ⟨t, h1, _, r, h2, h3⟩ := np_Right_sub_some_defines_clo_LegalTask_and_some_np_isRightTargetOf_clo_LegalFunction p hp
  ⟨r, h3, assigned_Right r t p ((np_hasRightTowards_inv_np_isRightTargetOf r t).2 h2) h1 hp⟩
theorem function_of_Duty (p : E) (hp : np_Duty (L := L) p) :
    ∃ r, clo_LegalFunction (L := L) r ∧ np_isAssignedPosition (L := L) r p :=
  let ⟨t, h1, _, r, h2, h3⟩ := np_Duty_sub_some_defines_clo_LegalTask_and_some_np_isDutyTargetOf_clo_LegalFunction p hp
  ⟨r, h3, assigned_Duty r t p ((np_hasDutyTowards_inv_np_isDutyTargetOf r t).2 h2) h1 hp⟩
theorem function_of_Privilege (p : E) (hp : np_Privilege (L := L) p) :
    ∃ r, clo_LegalFunction (L := L) r ∧ np_isAssignedPosition (L := L) r p :=
  let ⟨t, h1, _, r, h2, h3⟩ := np_Privilege_sub_some_defines_clo_LegalTask_and_some_np_isPrivilegeTargetOf_clo_LegalFunction p hp
  ⟨r, h3, assigned_Privilege r t p ((np_hasPrivilegeTowards_inv_np_isPrivilegeTargetOf r t).2 h2) h1 hp⟩
theorem function_of_NonRight (p : E) (hp : np_NonRight (L := L) p) :
    ∃ r, clo_LegalFunction (L := L) r ∧ np_isAssignedPosition (L := L) r p :=
  let ⟨t, h1, _, r, h2, h3⟩ := np_NonRight_sub_some_defines_clo_LegalTask_and_some_np_isNonRightTargetOf_clo_LegalFunction p hp
  ⟨r, h3, assigned_NonRight r t p ((np_hasNonRightTowards_inv_np_isNonRightTargetOf r t).2 h2) h1 hp⟩
theorem function_of_Power (p : E) (hp : np_Power (L := L) p) :
    ∃ r, clo_LegalFunction (L := L) r ∧ np_isAssignedPosition (L := L) r p :=
  let ⟨t, h1, _, r, h2, h3⟩ := np_Power_sub_some_defines_clo_LegalTask_and_some_np_isPowerTargetOf_clo_LegalFunction p hp
  ⟨r, h3, assigned_Power r t p ((np_hasPowerTowards_inv_np_isPowerTargetOf r t).2 h2) h1 hp⟩
theorem function_of_Liability (p : E) (hp : np_Liability (L := L) p) :
    ∃ r, clo_LegalFunction (L := L) r ∧ np_isAssignedPosition (L := L) r p :=
  let ⟨t, h1, _, r, h2, h3⟩ := np_Liability_sub_some_defines_clo_LegalTask_and_some_np_isLiabilityTargetOf_clo_LegalFunction p hp
  ⟨r, h3, assigned_Liability r t p ((np_hasLiabilityTowards_inv_np_isLiabilityTargetOf r t).2 h2) h1 hp⟩
theorem function_of_Immunity (p : E) (hp : np_Immunity (L := L) p) :
    ∃ r, clo_LegalFunction (L := L) r ∧ np_isAssignedPosition (L := L) r p :=
  let ⟨t, h1, _, r, h2, h3⟩ := np_Immunity_sub_some_defines_clo_LegalTask_and_some_np_isImmunityTargetOf_clo_LegalFunction p hp
  ⟨r, h3, assigned_Immunity r t p ((np_hasImmunityTowards_inv_np_isImmunityTargetOf r t).2 h2) h1 hp⟩
theorem function_of_Disability (p : E) (hp : np_Disability (L := L) p) :
    ∃ r, clo_LegalFunction (L := L) r ∧ np_isAssignedPosition (L := L) r p :=
  let ⟨t, h1, _, r, h2, h3⟩ := np_Disability_sub_some_defines_clo_LegalTask_and_some_np_isDisabilityTargetOf_clo_LegalFunction p hp
  ⟨r, h3, assigned_Disability r t p ((np_hasDisabilityTowards_inv_np_isDisabilityTargetOf r t).2 h2) h1 hp⟩
theorem function_of_Obligation (p : E) (hp : np_Obligation (L := L) p) :
    ∃ r, clo_LegalFunction (L := L) r ∧ np_isAssignedPosition (L := L) r p :=
  let ⟨t, h1, _, r, h2, h3⟩ := np_Obligation_sub_some_defines_clo_LegalTask_and_some_np_isObligationTargetOf_clo_LegalFunction p hp
  ⟨r, h3, assigned_Obligation r t p ((np_hasObligationTowards_inv_np_isObligationTargetOf r t).2 h2) h1 hp⟩

/-- Legal assets have no positions, although the domain `LegalRole` does not exclude them: something that is not an
agent would have to be a legal subject. -/
theorem asset_no_position (r p : E) (hr : clo_LegalAsset (L := L) r) : ¬ np_isAssignedPosition (L := L) r p := fun hp =>
  asset_needs_nonagent r hr fun y hy => clo_LegalSubject_sub_Agent y
    (classified_holds y r p (hasRole_sub_isClassifiedBy y r ((hasRole_inv_isRoleOf y r).2 hy)) hp).2

/-! ### Correlatives -/

theorem right_has_duty (r t : E) (h : np_hasRightTowards (L := L) r t) : ∃ r' : E, np_hasDutyTowards (L := L) r' t :=
  let ⟨r', h', _⟩ := some_np_isRightTargetOf_Thing_sub_some_np_isDutyTargetOf_Thing t ⟨r, (np_hasRightTowards_inv_np_isRightTargetOf r t).1 h, trivial⟩
  ⟨r', (np_hasDutyTowards_inv_np_isDutyTargetOf r' t).2 h'⟩
theorem duty_has_right (r t : E) (h : np_hasDutyTowards (L := L) r t) : ∃ r' : E, np_hasRightTowards (L := L) r' t :=
  let ⟨r', h', _⟩ := some_np_isDutyTargetOf_Thing_sub_some_np_isRightTargetOf_Thing t ⟨r, (np_hasDutyTowards_inv_np_isDutyTargetOf r t).1 h, trivial⟩
  ⟨r', (np_hasRightTowards_inv_np_isRightTargetOf r' t).2 h'⟩
theorem privilege_has_nonright (r t : E) (h : np_hasPrivilegeTowards (L := L) r t) : ∃ r' : E, np_hasNonRightTowards (L := L) r' t :=
  let ⟨r', h', _⟩ := some_np_isPrivilegeTargetOf_Thing_sub_some_np_isNonRightTargetOf_Thing t ⟨r, (np_hasPrivilegeTowards_inv_np_isPrivilegeTargetOf r t).1 h, trivial⟩
  ⟨r', (np_hasNonRightTowards_inv_np_isNonRightTargetOf r' t).2 h'⟩
theorem nonright_has_privilege (r t : E) (h : np_hasNonRightTowards (L := L) r t) : ∃ r' : E, np_hasPrivilegeTowards (L := L) r' t :=
  let ⟨r', h', _⟩ := some_np_isNonRightTargetOf_Thing_sub_some_np_isPrivilegeTargetOf_Thing t ⟨r, (np_hasNonRightTowards_inv_np_isNonRightTargetOf r t).1 h, trivial⟩
  ⟨r', (np_hasPrivilegeTowards_inv_np_isPrivilegeTargetOf r' t).2 h'⟩
theorem power_has_liability (r t : E) (h : np_hasPowerTowards (L := L) r t) : ∃ r' : E, np_hasLiabilityTowards (L := L) r' t :=
  let ⟨r', h', _⟩ := some_np_isPowerTargetOf_Thing_sub_some_np_isLiabilityTargetOf_Thing t ⟨r, (np_hasPowerTowards_inv_np_isPowerTargetOf r t).1 h, trivial⟩
  ⟨r', (np_hasLiabilityTowards_inv_np_isLiabilityTargetOf r' t).2 h'⟩
theorem liability_has_power (r t : E) (h : np_hasLiabilityTowards (L := L) r t) : ∃ r' : E, np_hasPowerTowards (L := L) r' t :=
  let ⟨r', h', _⟩ := some_np_isLiabilityTargetOf_Thing_sub_some_np_isPowerTargetOf_Thing t ⟨r, (np_hasLiabilityTowards_inv_np_isLiabilityTargetOf r t).1 h, trivial⟩
  ⟨r', (np_hasPowerTowards_inv_np_isPowerTargetOf r' t).2 h'⟩
theorem immunity_has_disability (r t : E) (h : np_hasImmunityTowards (L := L) r t) : ∃ r' : E, np_hasDisabilityTowards (L := L) r' t :=
  let ⟨r', h', _⟩ := some_np_isImmunityTargetOf_Thing_sub_some_np_isDisabilityTargetOf_Thing t ⟨r, (np_hasImmunityTowards_inv_np_isImmunityTargetOf r t).1 h, trivial⟩
  ⟨r', (np_hasDisabilityTowards_inv_np_isDisabilityTargetOf r' t).2 h'⟩
theorem disability_has_immunity (r t : E) (h : np_hasDisabilityTowards (L := L) r t) : ∃ r' : E, np_hasImmunityTowards (L := L) r' t :=
  let ⟨r', h', _⟩ := some_np_isDisabilityTargetOf_Thing_sub_some_np_isImmunityTargetOf_Thing t ⟨r, (np_hasDisabilityTowards_inv_np_isDisabilityTargetOf r t).1 h, trivial⟩
  ⟨r', (np_hasImmunityTowards_inv_np_isImmunityTargetOf r' t).2 h'⟩

end Positions
end CLO.Theorems
