/-
  The candidate mappings of `Bridge/Frictions.lean` are not consequences of the bridge: the joint
  model (`Bridge/Model.lean`) violates the conclusion each of them forces.
-/

import Bridge.Model

namespace Bridge.Independence

open DUL.Signature DOLCE.Basic.SignatureDb

/-- F1–F4 force some class to be empty; in the joint model these classes are inhabited
(`Bridge.satisfiable_Object`, `satisfiable_db_Endurant`, `satisfiable_de_Content`,
`satisfiable_db_Society`). F5 forces situations out of `db:Particular`; the joint model has
situations that are DOLCE particulars (27 of its 145 situations). -/
theorem situation_particular_consistent :
    ∃ (E : Type) (L : Type) (_ : Bridge.TheoryWithKeysBr E L) (x : E),
      Situation (L := L) x ∧ db_Particular x :=
  ⟨Bridge.Model.E, Bridge.Model.L, Bridge.Model.model, ⟨0, by decide⟩,
    (by decide +kernel : Bridge.Model.Situation ⟨0, by decide⟩),
    (by decide +kernel : Bridge.Model.db_Particular ⟨0, by decide⟩)⟩

end Bridge.Independence
