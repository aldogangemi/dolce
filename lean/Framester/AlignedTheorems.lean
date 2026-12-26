/-
  Consequences of joining Framester 1.9.3 to DUL 4.5 through the draft alignment
  `../framester/framester-DUL-alignment.ttl`. Hand-written.
-/
import Framester.Aligned.Axioms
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

/-- **A2.** The co-participation pattern defines an event as something with at least two participants,
so the alignment makes every DUL event have two distinct participants. -/
theorem A2_event_two_participants {x : E} (h : Event (L := Framester.Literal) x) :
    ∃ a b : E, a ≠ b ∧ hasParticipant (L := Framester.Literal) x a ∧ hasParticipant (L := Framester.Literal) x b := by
  obtain ⟨a, ha, b, hb, ne⟩ := (T.par_Event_def x).1 ((T.par_Event_def_2 x).2 h)
  exact ⟨a, b, fun e => ne e.symm, (T.par_hasParticipant_equiv_hasParticipant x a).1 ha.1,
    (T.par_hasParticipant_equiv_hasParticipant x b).1 hb.1⟩

/-- **A3.** The participation pattern makes every DUL object, frames included, take part in an event. -/
theorem A3_object_participates {x : E} (h : Object (L := Framester.Literal) x) :
    ∃ e : E, isParticipantIn (L := Framester.Literal) x e ∧ Event (L := Framester.Literal) e := by
  obtain ⟨e, he, hev⟩ := T.par_Object_sub_some_par_isParticipantIn_par_Event x ((T.par_Object_def x).2 h)
  exact ⟨e, (T.par_isParticipantIn_equiv_isParticipantIn x e).1 he, (T.par_Event_def_2 e).1 hev⟩

/-- **A4 (from F3).** `sameSettingAs` now links entities in one situation (DUL's chain) and also
situations that share an entity (Framester's chain). -/
theorem A4_both_readings {s t a b : E}
    (hsa : isSettingFor (L := Framester.Literal) s a) (hsb : isSettingFor (L := Framester.Literal) s b)
    (hta : isSettingFor (L := Framester.Literal) t a) :
    sameSettingAs (L := Framester.Literal) a b ∧ sameSettingAs (L := Framester.Literal) s t :=
  ⟨T.sameSettingAs_chain1 a s b
      ((T.sit_hasSetting_equiv_hasSetting a s).1 ((T.sit_hasSetting_inv_sit_isSettingFor a s).2
        ((T.sit_isSettingFor_equiv_isSettingFor s a).2 hsa))) hsb,
    T.sameSettingAs_chain2 s a t ((T.sit_isSettingFor_equiv_isSettingFor s a).2 hsa)
      ((T.sit_hasSetting_inv_sit_isSettingFor a t).2 ((T.sit_isSettingFor_equiv_isSettingFor t a).2 hta))⟩

end Framester.AlignedTheorems
