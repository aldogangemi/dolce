/-
  What the Framester schema does not entail, shown on the finite model `Framester/Core/Model.lean`.
  Hand-written. The named elements come from `models/scenario_framester.json`.
-/
import Framester.Core.Model

namespace Framester.Independence

open Framester.Patterns.SignatureCp Framester.WordNet.SignatureWn Framester.FrameNet.SignatureFn
  Framester.Core.SignatureFs

/-- **F3, corrected.** With the chain in DUL's order, two occurrences that share a participant are not
forced to be `sameSettingAs` each other. -/
theorem F3_situations_not_entailed :
    ∃ (E : Type) (_ : Framester.Core.TheoryFs E) (s t a : E),
      fs_FrameOccurrence s ∧ fs_FrameOccurrence t ∧ sit_isSettingFor s a ∧ sit_isSettingFor t a ∧ ¬ sameSettingAs s t :=
  ⟨Core.Model.E, Core.Model.model, ⟨140, by decide⟩, ⟨141, by decide⟩, ⟨142, by decide⟩,
    (by decide +kernel : Core.Model.fs_FrameOccurrence ⟨140, by decide⟩),
    (by decide +kernel : Core.Model.fs_FrameOccurrence ⟨141, by decide⟩),
    (by decide +kernel : Core.Model.sit_isSettingFor ⟨140, by decide⟩ ⟨142, by decide⟩),
    (by decide +kernel : Core.Model.sit_isSettingFor ⟨141, by decide⟩ ⟨142, by decide⟩),
    (by decide +kernel : ¬ Core.Model.sameSettingAs ⟨140, by decide⟩ ⟨141, by decide⟩)⟩

/-- A small worked example is consistent with the schema: the word "buy" evokes the FrameNet frame,
which has two distinct frame elements, one of them with a semantic type, and an occurrence whose
setting holds two entities. -/
theorem scenario_consistent :
    ∃ (E : Type) (_ : Framester.Core.TheoryFs E) (w f r₁ r₂ t o a b : E),
      wn_Word w ∧ fs_evokes w f ∧ fn_Frame f ∧ fn_hasFrameElement f r₁ ∧ fn_hasFrameElement f r₂ ∧ r₁ ≠ r₂ ∧
      fn_hasSemType r₁ t ∧ fs_occurrenceOf o f ∧ sit_isSettingFor o a ∧ sit_isSettingFor o b ∧ a ≠ b :=
  ⟨Core.Model.E, Core.Model.model, ⟨144, by decide⟩, ⟨136, by decide⟩, ⟨137, by decide⟩, ⟨138, by decide⟩,
    ⟨139, by decide⟩, ⟨140, by decide⟩, ⟨142, by decide⟩, ⟨143, by decide⟩,
    (by decide +kernel : Core.Model.wn_Word ⟨144, by decide⟩),
    (by decide +kernel : Core.Model.fs_evokes ⟨144, by decide⟩ ⟨136, by decide⟩),
    (by decide +kernel : Core.Model.fn_Frame ⟨136, by decide⟩),
    (by decide +kernel : Core.Model.fn_hasFrameElement ⟨136, by decide⟩ ⟨137, by decide⟩),
    (by decide +kernel : Core.Model.fn_hasFrameElement ⟨136, by decide⟩ ⟨138, by decide⟩),
    by decide,
    (by decide +kernel : Core.Model.fn_hasSemType ⟨137, by decide⟩ ⟨139, by decide⟩),
    (by decide +kernel : Core.Model.fs_occurrenceOf ⟨140, by decide⟩ ⟨136, by decide⟩),
    (by decide +kernel : Core.Model.sit_isSettingFor ⟨140, by decide⟩ ⟨142, by decide⟩),
    (by decide +kernel : Core.Model.sit_isSettingFor ⟨140, by decide⟩ ⟨143, by decide⟩),
    by decide⟩

end Framester.Independence
