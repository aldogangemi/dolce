/-
  Statements that DUL does NOT entail, each shown by a countermodel (`DUL.PreorderModel`, two
  elements, every pair related by `hasPart` and `hasProperPart`).
-/
import DUL.PreorderModel

namespace DUL

/-- DUL does not make `hasProperPart` irreflexive: some model has `hasProperPart x x`.
So "proper" is not enforced by the axioms (OWL 2 DL cannot state irreflexivity of a
transitive property). -/
theorem hasProperPart_irreflexivity_not_entailed :
    ¬ ∀ (E L : Type) [TheoryWithKeys E L] (x : E), ¬ Signature.hasProperPart (L := L) x x := by
  intro h
  exact @h PreorderModel.E PreorderModel.L PreorderModel.model ⟨0, by decide⟩
    (show PreorderModel.hasProperPart ⟨0, by decide⟩ ⟨0, by decide⟩ by decide +kernel)

/-- DUL does not make `hasPart` antisymmetric: parthood is a preorder, not a partial order,
so two distinct entities can be parts of each other. -/
theorem hasPart_antisymmetry_not_entailed :
    ¬ ∀ (E L : Type) [TheoryWithKeys E L] (x y : E),
      Signature.hasPart (L := L) x y → Signature.hasPart (L := L) y x → x = y := by
  intro h
  have := @h PreorderModel.E PreorderModel.L PreorderModel.model ⟨0, by decide⟩ ⟨1, by decide⟩
    (show PreorderModel.hasPart ⟨0, by decide⟩ ⟨1, by decide⟩ by decide +kernel)
    (show PreorderModel.hasPart ⟨1, by decide⟩ ⟨0, by decide⟩ by decide +kernel)
  exact absurd (congrArg Fin.val this) (by decide)

end DUL
