/-
  Observations on the DOLCE branches (basic 3.5, n-ary 4.5, epistemic), proved in Lean.
-/

import DOLCE.Epistemic.Axioms

namespace DOLCE.Theorems

universe u
variable {E : Type u} [DOLCE.Epistemic.TheoryDe E]

open DOLCE.Basic DOLCE.NaryRel DOLCE.Epistemic
open DOLCE.Basic.SignatureDb DOLCE.NaryRel.SignatureDn DOLCE.Epistemic.SignatureDe

/-- `de:BCNProperty` excludes a `bcnProperty` filler that is a region and one that is a concept,
while the range of `de:bcnProperty` is `Region ⊔ Concept`. So a `BCNProperty` content has no
`bcnProperty` at all: `BCNProperty ⊑ ¬∃bcnProperty.⊤`. If the intent was "a property content
whose property is neither a region nor a concept", the range axiom rules it out; if the intent
was "a content with no property slot", the two negated restrictions can be replaced by one. -/
theorem bcnProperty_has_no_property (x : E) (hx : de_BCNProperty x) : ∀ y, ¬ de_bcnProperty x y := by
  intro y h
  rcases DomainRangeDe.de_bcnProperty_range x y h with hr | hc
  · exact TaxonomyDe.de_BCNProperty_sub_not_some_de_bcnProperty_db_Region x hx ⟨y, h, hr⟩
  · exact TaxonomyDe.de_BCNProperty_sub_not_some_de_bcnProperty_de_Concept x hx ⟨y, h, hc⟩

end DOLCE.Theorems
