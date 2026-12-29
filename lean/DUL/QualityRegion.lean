/-
  The Quality-Region pattern (DUL 4.7), after a report by the developers of the SOMA ontology. Hand-written.
  The named elements come from `models/scenario_DUL.json`.
-/
import DUL.Theorems
import DUL.Scenario

namespace DUL.QualityRegion
universe u v
open Signature

section
variable {E : Type u} {L : Type v} [Theory E L]
open Taxonomy Disjointness Inverses

/-- **The problem up to DUL 4.6.** If physical attributes are regions for physical objects only (the axiom of
DUL 4.6, here a hypothesis), then no quality has a physical attribute as its region. -/
theorem no_quality_with_physical_attribute
    (old : ∀ r : E, PhysicalAttribute (L := L) r → ∀ x, isRegionFor (L := L) r x → PhysicalObject (L := L) x)
    (q r : E) (hq : Quality (L := L) q) (h : hasRegion (L := L) q r) : ¬ PhysicalAttribute (L := L) r :=
  fun hr => Object_disj_Quality q
    (PhysicalObject_sub_Object q (old r hr q ((hasRegion_inv_isRegionFor q r).1 h))) hq

/-- The same for social attributes. -/
theorem no_quality_with_social_attribute
    (old : ∀ r : E, SocialObjectAttribute (L := L) r → ∀ x, isRegionFor (L := L) r x → SocialObject (L := L) x)
    (q r : E) (hq : Quality (L := L) q) (h : hasRegion (L := L) q r) : ¬ SocialObjectAttribute (L := L) r :=
  fun hr => Object_disj_Quality q
    (SocialObject_sub_Object q (old r hr q ((hasRegion_inv_isRegionFor q r).1 h))) hq

/-- **DUL 4.7.** A quality with a physical attribute is a quality of some physical object. -/
theorem quality_of_physical_object (q r : E) (hq : Quality (L := L) q) (h : hasRegion (L := L) q r)
    (hr : PhysicalAttribute (L := L) r) : ∃ x, isQualityOf (L := L) q x ∧ PhysicalObject (L := L) x :=
  (PhysicalAttribute_sub_only_isRegionFor_PhysicalObject_or_some_isQualityOf_PhysicalObject r hr q
    ((hasRegion_inv_isRegionFor q r).1 h)).resolve_left
    fun ho => Object_disj_Quality q (PhysicalObject_sub_Object q ho) hq

/-- **DUL 4.7.** A quality with a social attribute is a quality of some social object. -/
theorem quality_of_social_object (q r : E) (hq : Quality (L := L) q) (h : hasRegion (L := L) q r)
    (hr : SocialObjectAttribute (L := L) r) : ∃ x, isQualityOf (L := L) q x ∧ SocialObject (L := L) x :=
  (SocialObjectAttribute_sub_only_isRegionFor_SocialObject_or_some_isQualityOf_SocialObject r hr q
    ((hasRegion_inv_isRegionFor q r).1 h)).resolve_left
    fun ho => Object_disj_Quality q (SocialObject_sub_Object q ho) hq

end

open Scenario

/-- Both uses are possible together: a cup is red, and its individual colour is red as well. -/
theorem physical_pattern_possible :
    ∃ (E L : Type) (_ : TheoryWithKeys E L) (x q r : E),
      PhysicalObject (L := L) x ∧ hasQuality (L := L) x q ∧ Quality (L := L) q ∧
      hasRegion (L := L) q r ∧ hasRegion (L := L) x r ∧ PhysicalAttribute (L := L) r :=
  ⟨Model.E, Model.L, Model.model, cup, colorOfCup, red,
    (by decide +kernel : Model.PhysicalObject cup), (by decide +kernel : Model.hasQuality cup colorOfCup),
    (by decide +kernel : Model.Quality colorOfCup), (by decide +kernel : Model.hasRegion colorOfCup red),
    (by decide +kernel : Model.hasRegion cup red), (by decide +kernel : Model.PhysicalAttribute red)⟩

/-- A preference for a proposal, as a quality of a social object. -/
theorem social_pattern_possible :
    ∃ (E L : Type) (_ : TheoryWithKeys E L) (x q r : E),
      SocialObject (L := L) x ∧ hasQuality (L := L) x q ∧ Quality (L := L) q ∧
      hasRegion (L := L) q r ∧ SocialObjectAttribute (L := L) r :=
  ⟨Model.E, Model.L, Model.model, proposal, preference, highlyPreferred,
    (by decide +kernel : Model.SocialObject proposal), (by decide +kernel : Model.hasQuality proposal preference),
    (by decide +kernel : Model.Quality preference),
    (by decide +kernel : Model.hasRegion preference highlyPreferred),
    (by decide +kernel : Model.SocialObjectAttribute highlyPreferred)⟩

end DUL.QualityRegion
