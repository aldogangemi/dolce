/-
  What the Framester schema does not entail, shown on the finite model `Framester/Core/Model.lean`.
  Hand-written. The named elements come from `models/scenario_framester.json`.
-/
import Framester.Core.Model

namespace Framester.Independence

open Framester.Patterns.SignatureCp Framester.WordNet.SignatureWn Framester.FrameNet.SignatureFn
  Framester.Lexica.SignatureLx Framester.Core.SignatureFs

/-- **F3, other half.** The intended reading of `sameSettingAs` is not entailed: a buyer and the goods
are in the setting of one frame occurrence, without being `sameSettingAs` each other. -/
theorem F3_intended_not_entailed :
    ∃ (E : Type) (_ : Framester.Core.TheoryFs E) (s a b : E),
      fs_FrameOccurrence s ∧ sit_isSettingFor s a ∧ sit_isSettingFor s b ∧ ¬ sameSettingAs a b :=
  ⟨Core.Model.E, Core.Model.model, ⟨123, by decide⟩, ⟨124, by decide⟩, ⟨125, by decide⟩,
    (by decide +kernel : Core.Model.fs_FrameOccurrence ⟨123, by decide⟩),
    (by decide +kernel : Core.Model.sit_isSettingFor ⟨123, by decide⟩ ⟨124, by decide⟩),
    (by decide +kernel : Core.Model.sit_isSettingFor ⟨123, by decide⟩ ⟨125, by decide⟩),
    (by decide +kernel : ¬ Core.Model.sameSettingAs ⟨124, by decide⟩ ⟨125, by decide⟩)⟩

/-- **F9.** The preposition data use the old IRI of `parent`, which Framester does not equate with
its own `po:parent`, so the preposition type hierarchy gives no `subsumedUnder`. -/
theorem F9_parent_not_subsumption :
    ∃ (E : Type) (_ : Framester.Core.TheoryFs E) (a b : E),
      po_PrepType a ∧ po_PrepType b ∧ poOld_parent a b ∧ ¬ po_parent a b ∧ ¬ fs_subsumedUnder a b :=
  ⟨Core.Model.E, Core.Model.model, ⟨129, by decide⟩, ⟨130, by decide⟩,
    (by decide +kernel : Core.Model.po_PrepType ⟨129, by decide⟩),
    (by decide +kernel : Core.Model.po_PrepType ⟨130, by decide⟩),
    (by decide +kernel : Core.Model.poOld_parent ⟨129, by decide⟩ ⟨130, by decide⟩),
    (by decide +kernel : ¬ Core.Model.po_parent ⟨129, by decide⟩ ⟨130, by decide⟩),
    (by decide +kernel : ¬ Core.Model.fs_subsumedUnder ⟨129, by decide⟩ ⟨130, by decide⟩)⟩

/-- A small worked example is consistent with the schema: the word "buy" evokes the FrameNet frame,
which has two distinct frame elements, one of them with a semantic type, and an occurrence whose
setting holds two entities. -/
theorem scenario_consistent :
    ∃ (E : Type) (_ : Framester.Core.TheoryFs E) (w f r₁ r₂ t o a b : E),
      wn_Word w ∧ fs_evokes w f ∧ fn_Frame f ∧ fn_hasFrameElement f r₁ ∧ fn_hasFrameElement f r₂ ∧ r₁ ≠ r₂ ∧
      fn_hasSemType r₁ t ∧ fs_occurrenceOf o f ∧ sit_isSettingFor o a ∧ sit_isSettingFor o b ∧ a ≠ b :=
  ⟨Core.Model.E, Core.Model.model, ⟨126, by decide⟩, ⟨119, by decide⟩, ⟨120, by decide⟩, ⟨121, by decide⟩,
    ⟨122, by decide⟩, ⟨123, by decide⟩, ⟨124, by decide⟩, ⟨125, by decide⟩,
    (by decide +kernel : Core.Model.wn_Word ⟨126, by decide⟩),
    (by decide +kernel : Core.Model.fs_evokes ⟨126, by decide⟩ ⟨119, by decide⟩),
    (by decide +kernel : Core.Model.fn_Frame ⟨119, by decide⟩),
    (by decide +kernel : Core.Model.fn_hasFrameElement ⟨119, by decide⟩ ⟨120, by decide⟩),
    (by decide +kernel : Core.Model.fn_hasFrameElement ⟨119, by decide⟩ ⟨121, by decide⟩),
    by decide,
    (by decide +kernel : Core.Model.fn_hasSemType ⟨120, by decide⟩ ⟨122, by decide⟩),
    (by decide +kernel : Core.Model.fs_occurrenceOf ⟨123, by decide⟩ ⟨119, by decide⟩),
    (by decide +kernel : Core.Model.sit_isSettingFor ⟨123, by decide⟩ ⟨124, by decide⟩),
    (by decide +kernel : Core.Model.sit_isSettingFor ⟨123, by decide⟩ ⟨125, by decide⟩),
    by decide⟩

end Framester.Independence
