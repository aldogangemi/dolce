/-
  What the Core Legal Ontology and its extensions do not entail, shown on the finite model `CLO/Model.lean`.
  Hand-written. The named elements come from `models/scenario_clo.json`.
-/
import CLO.Scenario

namespace CLO.Independence
open DUL.Signature CLO.Core.SignatureCl CLO.Positions.SignatureNp CLO.Scenario

local notation "Lit" => Unit

/-- **Correlatives.** The landlord has a right towards a task on which nobody has a duty. -/
theorem right_without_duty :
    ∃ (E : Type) (_ : TheoryWithKeysClo E Lit) (r t : E),
      np_hasRightTowards (L := Lit) r t ∧ ∀ d, ¬ np_hasDutyTowards (L := Lit) d t :=
  ⟨Model.E, Model.model, landlord, pay_rent,
    (by decide +kernel : Model.np_hasRightTowards landlord pay_rent),
    (by decide +kernel : ∀ d, ¬ Model.np_hasDutyTowards d pay_rent)⟩

/-- **Opposites.** One role can have a power and a disability towards the same task (see `CLO/Hohfeld.lean`
for why this is right for binary properties). -/
theorem power_and_disability :
    ∃ (E : Type) (_ : TheoryWithKeysClo E Lit) (r t : E),
      np_hasPowerTowards (L := Lit) r t ∧ np_hasDisabilityTowards (L := Lit) r t :=
  ⟨Model.E, Model.model, landlord, pay_rent,
    (by decide +kernel : Model.np_hasPowerTowards landlord pay_rent),
    (by decide +kernel : Model.np_hasDisabilityTowards landlord pay_rent)⟩

/-- One description can instantiate all nine kinds of position. -/
theorem all_positions_at_once :
    ∃ (E : Type) (_ : TheoryWithKeysClo E Lit) (d : E),
      np_Right (L := Lit) d ∧ np_NonRight (L := Lit) d ∧ np_Duty (L := Lit) d ∧ np_Privilege (L := Lit) d ∧ np_Power (L := Lit) d ∧
      np_Disability (L := Lit) d ∧ np_Liability (L := Lit) d ∧ np_Immunity (L := Lit) d ∧ np_Obligation (L := Lit) d :=
  ⟨Model.E, Model.model, all_positions,
    (by decide +kernel : Model.np_Right all_positions), (by decide +kernel : Model.np_NonRight all_positions),
    (by decide +kernel : Model.np_Duty all_positions), (by decide +kernel : Model.np_Privilege all_positions),
    (by decide +kernel : Model.np_Power all_positions), (by decide +kernel : Model.np_Disability all_positions),
    (by decide +kernel : Model.np_Liability all_positions), (by decide +kernel : Model.np_Immunity all_positions),
    (by decide +kernel : Model.np_Obligation all_positions)⟩

/-- **One individual is enough (8.6).** The only agent of a consciousness evidence can be a human being that is
itself the rational legal subject. -/
theorem single_human_subject :
    ∃ (E : Type) (_ : TheoryWithKeysClo E Lit) (f a : E),
      clo_ConsciousnessEvidence (L := Lit) f ∧ NaturalPerson (L := Lit) a ∧ clo_LegalSubject (L := Lit) a ∧
      clo_RationalAgent (L := Lit) a ∧ ∀ b, includesAgent (L := Lit) f b ↔ b = a :=
  ⟨Model.E, Model.model, alices_awareness, alice,
    (by decide +kernel : Model.clo_ConsciousnessEvidence alices_awareness),
    (by decide +kernel : Model.NaturalPerson alice), (by decide +kernel : Model.clo_LegalSubject alice),
    (by decide +kernel : Model.clo_RationalAgent alice),
    (by decide +kernel : ∀ b, Model.includesAgent alices_awareness b ↔ b = alice)⟩

/-- **Whose cognitive event?** Alice is the only agent of the fact, yet a cognitive event that the fact includes
involves Bob. The comment on `LegalCognitiveFact` says "some CognitiveEvent of that NaturalPerson". -/
theorem event_of_someone_else :
    ∃ (E : Type) (_ : TheoryWithKeysClo E Lit) (f e a b : E),
      clo_LegalCognitiveFact (L := Lit) f ∧ (∀ x, includesAgent (L := Lit) f x → x = a) ∧ includesEvent (L := Lit) f e ∧
      clo_CognitiveEvent (L := Lit) e ∧ involvesAgent (L := Lit) e b ∧ a ≠ b :=
  ⟨Model.E, Model.model, alices_awareness, bobs_thought, alice, bob,
    (by decide +kernel : Model.clo_LegalCognitiveFact alices_awareness),
    (by decide +kernel : ∀ x, Model.includesAgent alices_awareness x → x = alice),
    (by decide +kernel : Model.includesEvent alices_awareness bobs_thought),
    (by decide +kernel : Model.clo_CognitiveEvent bobs_thought),
    (by decide +kernel : Model.involvesAgent bobs_thought bob), by decide⟩

/-- **Natural and human facts** are not disjoint, although the comments oppose them. -/
theorem natural_human_overlap :
    ∃ (E : Type) (_ : TheoryWithKeysClo E Lit) (f : E), clo_NaturalLegalFact (L := Lit) f ∧ clo_HumanLegalFact (L := Lit) f :=
  ⟨Model.E, Model.model, natural_and_human, (by decide +kernel : Model.clo_NaturalLegalFact natural_and_human),
    (by decide +kernel : Model.clo_HumanLegalFact natural_and_human)⟩

/-- **Definitions of a status.** A legal norm that defines a `Status` need not be constitutive, hence need not be
a legal definition: `Status` is not under `LegalConcept`. -/
theorem status_norm_not_constitutive :
    ∃ (E : Type) (_ : TheoryWithKeysClo E Lit) (n s : E),
      clo_LegalNorm (L := Lit) n ∧ defines (L := Lit) n s ∧ clo_Status (L := Lit) s ∧ ¬ clo_ConstitutiveNorm (L := Lit) n ∧
      ¬ clo_LegalDefinition (L := Lit) n :=
  ⟨Model.E, Model.model, status_norm, in_force,
    (by decide +kernel : Model.clo_LegalNorm status_norm), (by decide +kernel : Model.defines status_norm in_force),
    (by decide +kernel : Model.clo_Status in_force), (by decide +kernel : ¬ Model.clo_ConstitutiveNorm status_norm),
    (by decide +kernel : ¬ Model.clo_LegalDefinition status_norm)⟩

/-- **Circumstances.** An extenuating circumstance need not have a crime as its setting; an aggravating one must. -/
theorem extenuating_without_crime :
    ∃ (E : Type) (_ : TheoryWithKeysClo E Lit) (c : E),
      clo_ExtenuatingCircumstance (L := Lit) c ∧ ∀ s, hasSetting (L := Lit) c s → ¬ clo_Crime (L := Lit) s :=
  ⟨Model.E, Model.model, extenuating, (by decide +kernel : Model.clo_ExtenuatingCircumstance extenuating),
    (by decide +kernel : ∀ s, Model.hasSetting extenuating s → ¬ Model.clo_Crime s)⟩

/-- **Institutions.** A legally constructed institution need not be a legal subject. -/
theorem institution_not_subject :
    ∃ (E : Type) (_ : TheoryWithKeysClo E Lit) (i : E),
      clo_LegallyConstructedInstitution (L := Lit) i ∧ ¬ clo_LegalSubject (L := Lit) i :=
  ⟨Model.E, Model.model, ministry, (by decide +kernel : Model.clo_LegallyConstructedInstitution ministry),
    (by decide +kernel : ¬ Model.clo_LegalSubject ministry)⟩

/-- A legal description can go unwritten in the legal sense: no legal text expresses it. It is then not a legal
norm (`Theorems.unwritten_not_norm`). -/
theorem unwritten_description :
    ∃ (E : Type) (_ : TheoryWithKeysClo E Lit) (d : E),
      clo_LegalDescription (L := Lit) d ∧ ∀ t, isExpressedBy (L := Lit) d t → ¬ clo_LegalText (L := Lit) t :=
  ⟨Model.E, Model.model, custom, (by decide +kernel : Model.clo_LegalDescription custom),
    (by decide +kernel : ∀ t, Model.isExpressedBy custom t → ¬ Model.clo_LegalText t)⟩

/-- A legal function can classify something that is no legal subject, with `isClassifiedBy`; with `hasRole` it
cannot (`Theorems.function_player_is_subject`). -/
theorem function_classifies_nonsubject :
    ∃ (E : Type) (_ : TheoryWithKeysClo E Lit) (x r : E),
      clo_LegalFunction (L := Lit) r ∧ isClassifiedBy (L := Lit) x r ∧ ¬ clo_LegalSubject (L := Lit) x :=
  ⟨Model.E, Model.model, ox, ili_worker, (by decide +kernel : Model.clo_LegalFunction ili_worker),
    (by decide +kernel : Model.isClassifiedBy ox ili_worker), (by decide +kernel : ¬ Model.clo_LegalSubject ox)⟩

/-- The two kinds of norm stay distinct: a regulative norm need not be constitutive. -/
theorem regulative_not_constitutive :
    ∃ (E : Type) (_ : TheoryWithKeysClo E Lit) (n : E), clo_RegulativeNorm (L := Lit) n ∧ ¬ clo_ConstitutiveNorm (L := Lit) n :=
  ⟨Model.E, Model.model, regulative_only, (by decide +kernel : Model.clo_RegulativeNorm regulative_only),
    (by decide +kernel : ¬ Model.clo_ConstitutiveNorm regulative_only)⟩

end CLO.Independence
