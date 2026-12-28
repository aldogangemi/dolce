/-
  What the Core Legal Ontology and its extensions do not entail, shown on the finite model `CLO/Model.lean`.
  Hand-written. The named elements come from `models/scenario_clo.json`.
-/
import CLO.Scenario

namespace CLO.Independence
open DUL.Signature CLO.Core.SignatureCl CLO.Positions.SignatureNp CLO.Ili.SignatureLi CLO.Scenario

local notation "Lit" => Unit

/-- **Positions of subjects.** A company that the landlord role classifies holds the right to the rent and not the
duty; the tenant, a human being, holds the duty and not the right. -/
theorem right_and_duty_holders :
    ∃ (E : Type) (_ : TheoryWithKeysClo E Lit) (c a r d t : E),
      SocialAgent (L := Lit) c ∧ NaturalPerson (L := Lit) a ∧ np_Right (L := Lit) r ∧ np_Duty (L := Lit) d ∧
      defines (L := Lit) r t ∧ defines (L := Lit) d t ∧ (∀ p, np_holdsPosition (L := Lit) c p ↔ p = r) ∧
      ∀ p, np_holdsPosition (L := Lit) a p ↔ p = d :=
  ⟨Model.E, Model.model, company, alice, rent_right, rent_duty, pay_rent,
    (by decide +kernel : Model.SocialAgent company), (by decide +kernel : Model.NaturalPerson alice),
    (by decide +kernel : Model.np_Right rent_right), (by decide +kernel : Model.np_Duty rent_duty),
    (by decide +kernel : Model.defines rent_right pay_rent), (by decide +kernel : Model.defines rent_duty pay_rent),
    (by decide +kernel : ∀ p, Model.np_holdsPosition company p ↔ p = rent_right),
    (by decide +kernel : ∀ p, Model.np_holdsPosition alice p ↔ p = rent_duty)⟩

/-- Will and consciousness evidences are no longer objects (since 8.7): no situation has to be. -/
theorem will_not_object :
    ∃ (E : Type) (_ : TheoryWithKeysClo E Lit) (i w : E),
      clo_IntentionalityEvidence (L := Lit) i ∧ isSettingFor (L := Lit) i w ∧ clo_WillEvidence (L := Lit) w ∧
      ∀ s : E, Situation (L := Lit) s → ¬ Object (L := Lit) s :=
  ⟨Model.E, Model.model, intention, will, (by decide +kernel : Model.clo_IntentionalityEvidence intention),
    (by decide +kernel : Model.isSettingFor intention will), (by decide +kernel : Model.clo_WillEvidence will),
    (by decide +kernel : ∀ s, Model.Situation s → ¬ Model.Object s)⟩

/-- **Opposites.** One role can have a power and a disability towards the same task (see `CLO/Hohfeld.lean`
for why this is right for binary properties). -/
theorem power_and_disability :
    ∃ (E : Type) (_ : TheoryWithKeysClo E Lit) (r t : E),
      np_hasPowerTowards (L := Lit) r t ∧ np_hasDisabilityTowards (L := Lit) r t :=
  ⟨Model.E, Model.model, landlord, end_lease,
    (by decide +kernel : Model.np_hasPowerTowards landlord end_lease),
    (by decide +kernel : Model.np_hasDisabilityTowards landlord end_lease)⟩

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
involves Bob. This is intended (Aldo, December 2026). -/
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

/-- **Statuses.** A `Status`, such as a courtesy title, need not be a legal status. -/
theorem status_not_legal :
    ∃ (E : Type) (_ : TheoryWithKeysClo E Lit) (s : E), clo_Status (L := Lit) s ∧ ¬ clo_LegalStatus (L := Lit) s :=
  ⟨Model.E, Model.model, courtesy_title, (by decide +kernel : Model.clo_Status courtesy_title),
    (by decide +kernel : ¬ Model.clo_LegalStatus courtesy_title)⟩

/-- **Assets.** A legal asset, such as a new kind of carbon credit, can exist before anything plays it. -/
theorem unplayed_asset :
    ∃ (E : Type) (_ : TheoryWithKeysClo E Lit) (r : E), clo_LegalAsset (L := Lit) r ∧ ∀ y, ¬ isRoleOf (L := Lit) r y :=
  ⟨Model.E, Model.model, carbon_credit, (by decide +kernel : Model.clo_LegalAsset carbon_credit),
    (by decide +kernel : ∀ y, ¬ Model.isRoleOf carbon_credit y)⟩

/-- **Procedures.** A judgment procedure can exist while nothing satisfies the legal descriptions it describes. -/
theorem procedure_without_case :
    ∃ (E : Type) (_ : TheoryWithKeysClo E Lit) (p : E),
      clo_JudgmentProcedure (L := Lit) p ∧ ∀ d, describes (L := Lit) p d → ∀ s, ¬ satisfies (L := Lit) s d :=
  ⟨Model.E, Model.model, class_action, (by decide +kernel : Model.clo_JudgmentProcedure class_action),
    (by decide +kernel : ∀ d, Model.describes class_action d → ∀ s, ¬ Model.satisfies s d)⟩

/-- **Custom.** An unwritten custom is a social norm and not a legal norm, and can be part of the law
(`lili:Law`). -/
theorem custom_is_social_norm :
    ∃ (E : Type) (_ : TheoryWithKeysClo E Lit) (n l : E),
      clo_SocialNorm (L := Lit) n ∧ (∀ t, isExpressedBy (L := Lit) n t → ¬ clo_LegalText (L := Lit) t) ∧
      ¬ clo_LegalNorm (L := Lit) n ∧ lili_Law (L := Lit) l ∧ hasMember (L := Lit) l n :=
  ⟨Model.E, Model.model, custom, law_of_the_land, (by decide +kernel : Model.clo_SocialNorm custom),
    (by decide +kernel : ∀ t, Model.isExpressedBy custom t → ¬ Model.clo_LegalText t),
    (by decide +kernel : ¬ Model.clo_LegalNorm custom), (by decide +kernel : Model.lili_Law law_of_the_land),
    (by decide +kernel : Model.hasMember law_of_the_land custom)⟩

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
