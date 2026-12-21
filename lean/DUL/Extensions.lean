/-
  Lean-only extensions of DUL: axioms that OWL 2 DL cannot state.
  * `hasProperPart` irreflexive: OWL 2 DL forbids irreflexivity on a non-simple (here transitive)
    property.
  * `hasPart` antisymmetric: OWL 2 has asymmetry but no antisymmetry.
  `DUL.Independence` shows neither follows from DUL; `extended_consistent` shows adding both
  keeps the theory consistent. Per-class satisfiability is in `DUL.ExtensionsSat` (generated).
  `associatedWithClosure` is the symmetric-transitive closure of `associatedWith`, given as a
  definition (conservative, available on demand) rather than as axioms.
-/
import DUL.Model
import DUL.D0.Model

namespace DUL
universe u v

/-- Mereological axioms beyond OWL 2 DL. -/
class Mereology (E : Type u) (L : outParam (Type v)) extends Signature E L where
  /-- Nothing is a proper part of itself. -/
  hasProperPart_irrefl : ∀ x, ¬ hasProperPart x x
  /-- Mutual parts are identical. -/
  hasPart_antisymm : ∀ x y, hasPart x y → hasPart y x → x = y

/-- DUL (with its key) plus the Lean-only mereology axioms. -/
class TheoryExtended (E : Type u) (L : outParam (Type v)) extends TheoryWithKeys E L, Mereology E L

section
variable {E : Type u} {L : Type v} [TheoryExtended E L]
open Signature Mereology PropertyHierarchy Inverses PropertyCharacteristics

/-- `hasProperPart` is asymmetric (irreflexive and transitive). -/
theorem hasProperPart_asymm (x y : E) (h : hasProperPart (L := L) x y) :
    ¬ hasProperPart (L := L) y x :=
  fun h' => hasProperPart_irrefl x (hasProperPart_trans x y x h h')

/-- `isPropertPartOf` (sic, the DUL IRI) is irreflexive too. -/
theorem isPropertPartOf_irrefl (x : E) : ¬ isPropertPartOf (L := L) x x :=
  fun h => hasProperPart_irrefl x ((hasProperPart_inv_isPropertPartOf x x).2 h)

/-- A proper part is a part and is distinct from the whole. -/
theorem hasProperPart_ne (x y : E) (h : hasProperPart (L := L) x y) : x ≠ y := by
  rintro rfl; exact hasProperPart_irrefl x h

/-- `hasPart` is a partial order: reflexive, transitive, antisymmetric. -/
theorem hasPart_partialOrder :
    (∀ x : E, hasPart (L := L) x x) ∧
    (∀ x y z : E, hasPart (L := L) x y → hasPart (L := L) y z → hasPart (L := L) x z) ∧
    (∀ x y : E, hasPart (L := L) x y → hasPart (L := L) y x → x = y) :=
  ⟨hasPart_refl, hasPart_trans, hasPart_antisymm⟩

end

/-- Symmetric-transitive closure of `associatedWith`, defined on demand rather than axiomatised. -/
inductive associatedWithClosure {E : Type u} {L : Type v} [Signature E L] : E → E → Prop
  | base {x y : E} : Signature.associatedWith (L := L) x y → associatedWithClosure x y
  | symm {x y : E} : associatedWithClosure x y → associatedWithClosure y x
  | trans {x y z : E} : associatedWithClosure x y → associatedWithClosure y z →
      associatedWithClosure x z

namespace Model

theorem ax_hasProperPart_irrefl : ∀ x, ¬ hasProperPart x x :=
  Kit.irrefl (n := N) (R := r_hasProperPart) (by decide +kernel)

theorem ax_hasPart_antisymm : ∀ x y, hasPart x y → hasPart y x → x = y :=
  Kit.antisymm (n := N) (R := r_hasPart) (by decide +kernel)

/-- The 86-element model also satisfies the extensions. -/
instance modelExtended : TheoryExtended E L :=
  { model with
    hasProperPart_irrefl := ax_hasProperPart_irrefl
    hasPart_antisymm := ax_hasPart_antisymm }

end Model

/-- The extended theory is consistent. -/
theorem extended_consistent : Nonempty (Σ (E : Type) (L : Type), TheoryExtended E L) :=
  ⟨⟨Model.E, Model.L, Model.modelExtended⟩⟩


/-! The same extension on top of DUL + d0. -/

/-- DUL + d0 (with keys) plus the Lean-only mereology axioms. -/
class TheoryExtendedD0 (E : Type u) (L : outParam (Type v)) extends
    D0.TheoryWithKeysD0 E L, Mereology E L

namespace D0Model

theorem ax_hasProperPart_irrefl : ∀ x, ¬ hasProperPart x x :=
  Kit.irrefl (n := N) (R := r_hasProperPart) (by decide +kernel)

theorem ax_hasPart_antisymm : ∀ x y, hasPart x y → hasPart y x → x = y :=
  Kit.antisymm (n := N) (R := r_hasPart) (by decide +kernel)

instance modelExtended : TheoryExtendedD0 E L :=
  { model with
    hasProperPart_irrefl := ax_hasProperPart_irrefl
    hasPart_antisymm := ax_hasPart_antisymm }

end D0Model

/-- DUL + d0 + the mereology extensions is consistent. -/
theorem extendedD0_consistent : Nonempty (Σ (E : Type) (L : Type), TheoryExtendedD0 E L) :=
  ⟨⟨D0Model.E, D0Model.L, D0Model.modelExtended⟩⟩


end DUL
