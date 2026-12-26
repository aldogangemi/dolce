/-
  Consequences of joining Framester 1.9.4 (proposed) to DUL 4.5 and d0 through the draft alignment
  `../framester/framester-DUL-alignment.ttl`. Hand-written.
-/
import Framester.Aligned.Axioms
import Framester.Aligned.Model
import Framester.Theorems

namespace Framester.AlignedTheorems

open DUL.Signature Framester.Patterns.SignatureCp Framester.Core.SignatureFs

universe u
variable {E : Type u} [T : Framester.Aligned.TheoryFa E]

/-- Frames are DUL descriptions, frame occurrences are DUL situations, word senses' class
`UnaryProjection` falls under DUL concepts. -/
theorem frame_description {x : E} (h : fs_Frame x) : Description (L := Framester.Literal) x :=
  (T.des_Description_def x).1 (T.fs_Frame_sub_des_Description x h)

theorem occurrence_situation {x : E} (h : fs_FrameOccurrence x) : Situation (L := Framester.Literal) x :=
  (T.sit_Situation_def x).1 (T.fs_FrameOccurrence_sub_sit_Situation x h)

theorem unaryProjection_concept {x : E} (h : fs_UnaryProjection x) : Concept (L := Framester.Literal) x :=
  (T.cla_Concept_def_2 x).1 (T.fs_UnaryProjection_sub_cla_Concept x h)

/-- **A1 (from F1).** No Framester semantic role is a DUL `Role`. -/
theorem A1_semanticRole_not_role {x : E} (h : fs_SemanticRole x) (hr : Role (L := Framester.Literal) x) : False :=
  Framester.Theorems.F1_role_not_concept h ((T.cla_Concept_def_2 x).2 (T.Role_sub_Concept x hr))

/-- **A2, corrected.** If an event has two participants, they co-participate; nothing is required of an
event with fewer (see `A2_solo_event`). -/
theorem A2_coparticipation {e a b : E}
    (ha : hasParticipant (L := Framester.Literal) e a) (hb : hasParticipant (L := Framester.Literal) e b) :
    coparticipatesWith (L := Framester.Literal) a b :=
  T.coparticipatesWith_chain1 a e b ((T.hasParticipant_inv_isParticipantIn e a).1 ha) hb

/-- A DUL event with exactly one participant is possible, since the alignment places the
(co-)participation patterns under DUL instead of equating them with it. -/
theorem A2_solo_event :
    ∃ (E : Type) (_ : Framester.Aligned.TheoryWithKeysFa E) (e a : E),
      Event (L := Framester.Literal) e ∧ hasParticipant (L := Framester.Literal) e a ∧
      ∀ b, hasParticipant (L := Framester.Literal) e b → b = a :=
  ⟨Aligned.Model.E, Aligned.Model.model, ⟨228, by decide⟩, ⟨229, by decide⟩,
    (by decide +kernel : Aligned.Model.Event ⟨228, by decide⟩),
    (by decide +kernel : Aligned.Model.hasParticipant ⟨228, by decide⟩ ⟨229, by decide⟩),
    (by decide +kernel : ∀ b, Aligned.Model.hasParticipant ⟨228, by decide⟩ b → b = ⟨229, by decide⟩)⟩

/-- **A3.** The chains of Framester and of DUL now say the same thing. -/
theorem A3_same_reading {s a b : E} (ha : sit_isSettingFor s a) (hb : isSettingFor (L := Framester.Literal) s b) :
    sameSettingAs (L := Framester.Literal) a b :=
  Framester.Theorems.F3_entities_sharing_situation ha ((T.sit_isSettingFor_equiv_isSettingFor s b).2 hb)

end Framester.AlignedTheorems
