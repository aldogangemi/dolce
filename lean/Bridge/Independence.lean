/-
  The candidate mappings of `Bridge/Frictions.lean` are not consequences of the bridge: the joint
  model (`Bridge/Model.lean`) violates the conclusion each of them forces.
-/

import Bridge.Model

namespace Bridge.Independence

open DUL.Signature DOLCE.Basic.SignatureDb DOLCE.NaryRel.SignatureDn

/-- F1–F4 force some class to be empty; in the joint model these classes are inhabited
(`Bridge.satisfiable_Object`, `satisfiable_db_Endurant`, `satisfiable_de_Content`,
`satisfiable_db_Society`). F5 forces situations out of `db:Particular`; the joint model has
a situation that is a DOLCE particular (element 170, seeded by `models/scenario_bridge.json`). -/
theorem situation_particular_consistent :
    ∃ (E : Type) (L : Type) (_ : Bridge.TheoryWithKeysBr E L) (x : E),
      Situation (L := L) x ∧ db_Particular x :=
  ⟨Bridge.Model.E, Bridge.Model.L, Bridge.Model.model, ⟨170, by decide⟩,
    (by decide +kernel : Bridge.Model.Situation ⟨170, by decide⟩),
    (by decide +kernel : Bridge.Model.db_Particular ⟨170, by decide⟩)⟩

/-- **F6 resolved (DUL 4.5).** With `includesTime` and `includesAttribute` no longer under
`includesEntity`, the Attribution keys no longer collapse: the joint model has two distinct DOLCE
quale reifications (elements 164 and 165) of two distinct qualities (166, 167) with the same region
(168) at the same time (169). Two roses can be the same red at t. -/
theorem F6_resolved :
    ∃ (E : Type) (L : Type) (_ : Bridge.TheoryWithKeysBr E L) (a b q₁ q₂ r t : E),
      a ≠ b ∧ q₁ ≠ q₂ ∧ dn_RRelTempQuale a ∧ dn_RRelTempQuale b ∧
      dn_tempQualeQuality a q₁ ∧ dn_tempQualeQuality b q₂ ∧
      dn_tempQualeRegion a r ∧ dn_tempQualeRegion b r ∧ dn_rRelTime a t ∧ dn_rRelTime b t :=
  ⟨Bridge.Model.E, Bridge.Model.L, Bridge.Model.model, ⟨164, by decide⟩, ⟨165, by decide⟩,
    ⟨166, by decide⟩, ⟨167, by decide⟩, ⟨168, by decide⟩, ⟨169, by decide⟩,
    by decide, by decide,
    (by decide +kernel : Bridge.Model.dn_RRelTempQuale ⟨164, by decide⟩),
    (by decide +kernel : Bridge.Model.dn_RRelTempQuale ⟨165, by decide⟩),
    (by decide +kernel : Bridge.Model.dn_tempQualeQuality ⟨164, by decide⟩ ⟨166, by decide⟩),
    (by decide +kernel : Bridge.Model.dn_tempQualeQuality ⟨165, by decide⟩ ⟨167, by decide⟩),
    (by decide +kernel : Bridge.Model.dn_tempQualeRegion ⟨164, by decide⟩ ⟨168, by decide⟩),
    (by decide +kernel : Bridge.Model.dn_tempQualeRegion ⟨165, by decide⟩ ⟨168, by decide⟩),
    (by decide +kernel : Bridge.Model.dn_rRelTime ⟨164, by decide⟩ ⟨169, by decide⟩),
    (by decide +kernel : Bridge.Model.dn_rRelTime ⟨165, by decide⟩ ⟨169, by decide⟩)⟩

end Bridge.Independence
