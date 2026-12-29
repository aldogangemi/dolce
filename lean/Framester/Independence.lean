/-
  What the Framester schema (1.9.5) does not entail, and what it allows, shown on the finite
  model `Framester/Core/Model.lean`. Hand-written. The named elements come from
  `models/scenario_framester.json`. The labels F1-F9 are the findings about version 1.9.3.
-/
import Framester.Core.Scenario

namespace Framester.Independence

open DUL.Signature Framester.Patterns.SignatureCp Framester.WordNet.SignatureWn
  Framester.FrameNet.SignatureFn Framester.Core.SignatureFs Framester.Core.Scenario

/-- **F1, F2, resolved.** A frame can be the type of its occurrence, being both a concept and a description,
and its roles classify the entities in the occurrence. -/
theorem dual_frame :
    ∃ (E : Type) (_ : Framester.Core.TheoryWithKeysFs E) (o f r x : E),
      fs_FrameOccurrence o ∧ rdf_type o f ∧ fs_Frame f ∧ Concept (L := Framester.Literal) f ∧ Description (L := Framester.Literal) f ∧ fs_semanticRole f r ∧ Concept (L := Framester.Literal) r ∧ isClassifiedBy (L := Framester.Literal) x r ∧ fs_playsRoleIn x f :=
  ⟨Core.Model.E, Core.Model.model, occurrence, frame_buy, role_buyer, john,
    (by decide +kernel : Core.Model.fs_FrameOccurrence occurrence),
    (by decide +kernel : Core.Model.rdf_type occurrence frame_buy),
    (by decide +kernel : Core.Model.fs_Frame frame_buy),
    (by decide +kernel : Core.Model.Concept frame_buy),
    (by decide +kernel : Core.Model.Description frame_buy),
    (by decide +kernel : Core.Model.fs_semanticRole frame_buy role_buyer),
    (by decide +kernel : Core.Model.Concept role_buyer),
    (by decide +kernel : Core.Model.isClassifiedBy john role_buyer),
    (by decide +kernel : Core.Model.fs_playsRoleIn john frame_buy)⟩

/-- **F3, resolved.** Two occurrences that share a participant are not forced to be `sameSettingAs` each other. -/
theorem F3_situations_not_entailed :
    ∃ (E : Type) (_ : Framester.Core.TheoryWithKeysFs E) (s t a : E),
      isSettingFor (L := Framester.Literal) s a ∧ isSettingFor (L := Framester.Literal) t a ∧ ¬ sameSettingAs (L := Framester.Literal) s t :=
  ⟨Core.Model.E, Core.Model.model, occurrence, occurrence_2, john,
    (by decide +kernel : Core.Model.isSettingFor occurrence john),
    (by decide +kernel : Core.Model.isSettingFor occurrence_2 john),
    (by decide +kernel : ¬ Core.Model.sameSettingAs occurrence occurrence_2)⟩

/-- **Selections.** A role can have more than two selectional types. -/
theorem three_selections :
    ∃ (E : Type) (_ : Framester.Core.TheoryWithKeysFs E) (r a b c : E),
      fs_SemanticRole r ∧ fs_unarySelection r a ∧ fs_unarySelection r b ∧ fs_unarySelection r c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c :=
  ⟨Core.Model.E, Core.Model.model, role_buyer, type_sentient, type_organization, type_state,
    (by decide +kernel : Core.Model.fs_SemanticRole role_buyer),
    (by decide +kernel : Core.Model.fs_unarySelection role_buyer type_sentient),
    (by decide +kernel : Core.Model.fs_unarySelection role_buyer type_organization),
    (by decide +kernel : Core.Model.fs_unarySelection role_buyer type_state), by decide, by decide, by decide⟩

/-- The schema does not say that a projection of a projection is a projection (compare
`Projective.isProjection_trans`): Sentient is one of Buyer, Buyer of the frame, Sentient not of the frame. -/
theorem projectionOf_not_transitive :
    ∃ (E : Type) (_ : Framester.Core.TheoryWithKeysFs E) (c r f : E),
      fs_projectionOf c r ∧ fs_projectionOf r f ∧ ¬ fs_projectionOf c f :=
  ⟨Core.Model.E, Core.Model.model, type_sentient, role_buyer, frame_buy,
    (by decide +kernel : Core.Model.fs_projectionOf type_sentient role_buyer),
    (by decide +kernel : Core.Model.fs_projectionOf role_buyer frame_buy),
    (by decide +kernel : ¬ Core.Model.fs_projectionOf type_sentient frame_buy)⟩

/-- **F5, resolved.** Frame elements that exclude each other do not subsume each other. -/
theorem F5_excludes_no_subsumption :
    ∃ (E : Type) (_ : Framester.Core.TheoryWithKeysFs E) (a b : E),
      fn_excludes a b ∧ ¬ fs_subsumes a b ∧ ¬ fs_subsumes b a :=
  ⟨Core.Model.E, Core.Model.model, role_buyer, role_goods,
    (by decide +kernel : Core.Model.fn_excludes role_buyer role_goods),
    (by decide +kernel : ¬ Core.Model.fs_subsumes role_buyer role_goods),
    (by decide +kernel : ¬ Core.Model.fs_subsumes role_goods role_buyer)⟩

/-- **F6, resolved.** A frame with a semantic type is not a binary projection, and the type is no selection. -/
theorem F6_frame_semType :
    ∃ (E : Type) (_ : Framester.Core.TheoryWithKeysFs E) (f t : E),
      fn_Frame f ∧ fn_hasSemType f t ∧ ¬ fs_BinaryProjection f ∧ ¬ fs_unarySelection f t :=
  ⟨Core.Model.E, Core.Model.model, frame_buy, type_non_lexical,
    (by decide +kernel : Core.Model.fn_Frame frame_buy),
    (by decide +kernel : Core.Model.fn_hasSemType frame_buy type_non_lexical),
    (by decide +kernel : ¬ Core.Model.fs_BinaryProjection frame_buy),
    (by decide +kernel : ¬ Core.Model.fs_unarySelection frame_buy type_non_lexical)⟩

/-- **A2, resolved.** An event can have a single participant. -/
theorem A2_solo_event :
    ∃ (E : Type) (_ : Framester.Core.TheoryWithKeysFs E) (e a : E),
      Event (L := Framester.Literal) e ∧ hasParticipant (L := Framester.Literal) e a ∧
      ∀ b, hasParticipant (L := Framester.Literal) e b → b = a :=
  ⟨Core.Model.E, Core.Model.model, solo_event, solo_walker,
    (by decide +kernel : Core.Model.Event solo_event),
    (by decide +kernel : Core.Model.hasParticipant solo_event solo_walker),
    (by decide +kernel : ∀ b, Core.Model.hasParticipant solo_event b → b = solo_walker)⟩

/-- **F4, resolved.** A synset can have a DOLCE-Zero class different from its DUL class. -/
theorem F4_distinct_classes :
    ∃ (E : Type) (_ : Framester.Core.TheoryWithKeysFs E) (s c d : E),
      wn_Synset s ∧ o2d_d0 s c ∧ o2d_dul s d ∧ c ≠ d :=
  ⟨Core.Model.E, Core.Model.model, synset_buy, class_d0, class_dul,
    (by decide +kernel : Core.Model.wn_Synset synset_buy),
    (by decide +kernel : Core.Model.o2d_d0 synset_buy class_d0),
    (by decide +kernel : Core.Model.o2d_dul synset_buy class_dul), by decide⟩

/-- **F8, resolved.** Two prepositions can share a sense and stay distinct words. -/
theorem F8_synonyms :
    ∃ (E : Type) (_ : Framester.Core.TheoryWithKeysFs E) (s v w : E),
      poOld_oprep s v ∧ poOld_oprep s w ∧ v ≠ w :=
  ⟨Core.Model.E, Core.Model.model, prep_sense, word_beneath, word_underneath,
    (by decide +kernel : Core.Model.poOld_oprep prep_sense word_beneath),
    (by decide +kernel : Core.Model.poOld_oprep prep_sense word_underneath), by decide⟩

/-- **Roles classify any entity (DUL 4.6).** One role can classify an object and an event. -/
theorem role_of_object_and_event :
    ∃ (E : Type) (_ : Framester.Core.TheoryWithKeysFs E) (r a e : E),
      fs_SemanticRole r ∧ Object (L := Framester.Literal) a ∧ isClassifiedBy (L := Framester.Literal) a r ∧ Event (L := Framester.Literal) e ∧ isClassifiedBy (L := Framester.Literal) e r :=
  ⟨Core.Model.E, Core.Model.model, role_theme, solo_walker, solo_event,
    (by decide +kernel : Core.Model.fs_SemanticRole role_theme),
    (by decide +kernel : Core.Model.Object solo_walker),
    (by decide +kernel : Core.Model.isClassifiedBy solo_walker role_theme),
    (by decide +kernel : Core.Model.Event solo_event),
    (by decide +kernel : Core.Model.isClassifiedBy solo_event role_theme)⟩

/-- **`playsRoleIn` means "does play".** Being classified by a type that a role selects is not playing a role,
neither in the frame nor in the role. -/
theorem selection_does_not_play :
    ∃ (E : Type) (_ : Framester.Core.TheoryWithKeysFs E) (x c r f : E),
      isClassifiedBy (L := Framester.Literal) x c ∧ fs_unarySelection r c ∧ fs_semanticRole f r ∧ ¬ fs_playsRoleIn x r ∧ ¬ fs_playsRoleIn x f :=
  ⟨Core.Model.E, Core.Model.model, anna, type_sentient, role_buyer, frame_buy,
    (by decide +kernel : Core.Model.isClassifiedBy anna type_sentient),
    (by decide +kernel : Core.Model.fs_unarySelection role_buyer type_sentient),
    (by decide +kernel : Core.Model.fs_semanticRole frame_buy role_buyer),
    (by decide +kernel : ¬ Core.Model.fs_playsRoleIn anna role_buyer),
    (by decide +kernel : ¬ Core.Model.fs_playsRoleIn anna frame_buy)⟩

/-- **Playing a role at a time.** A `Classification` of a person as buyer, at a time, makes the person play a role
in the frame, while the time interval and the role itself are not classified as buyer. -/
theorem buyer_at_a_time :
    ∃ (E : Type) (_ : Framester.Core.TheoryWithKeysFs E) (c x r t f : E),
      Classification (L := Framester.Literal) c ∧ includesEntity (L := Framester.Literal) c x ∧ includesConcept (L := Framester.Literal) c r ∧ includesTime (L := Framester.Literal) c t ∧
      fs_playsRoleIn x f ∧ ¬ isClassifiedBy (L := Framester.Literal) t r ∧ ¬ isClassifiedBy (L := Framester.Literal) r r :=
  ⟨Core.Model.E, Core.Model.model, being_buyer, carl, role_buyer, last_week, frame_buy,
    (by decide +kernel : Core.Model.Classification being_buyer),
    (by decide +kernel : Core.Model.includesEntity being_buyer carl),
    (by decide +kernel : Core.Model.includesConcept being_buyer role_buyer),
    (by decide +kernel : Core.Model.includesTime being_buyer last_week),
    (by decide +kernel : Core.Model.fs_playsRoleIn carl frame_buy),
    (by decide +kernel : ¬ Core.Model.isClassifiedBy last_week role_buyer),
    (by decide +kernel : ¬ Core.Model.isClassifiedBy role_buyer role_buyer)⟩

/-- **Permissive overlap (DUL 4.6).** An object can overlap a region. -/
theorem object_overlaps_region :
    ∃ (E : Type) (_ : Framester.Core.TheoryWithKeysFs E) (a r : E),
      Object (L := Framester.Literal) a ∧ Region (L := Framester.Literal) r ∧ overlaps (L := Framester.Literal) a r :=
  ⟨Core.Model.E, Core.Model.model, solo_walker, some_region,
    (by decide +kernel : Core.Model.Object solo_walker),
    (by decide +kernel : Core.Model.Region some_region),
    (by decide +kernel : Core.Model.overlaps solo_walker some_region)⟩

/-- **The two `expresses` are not aligned.** Neither `dul:expresses ⊑ sem:expresses` nor its converse is
entailed. The schema only links the two with `skos:closeMatch`. -/
theorem expresses_not_aligned :
    ∃ (E : Type) (_ : Framester.Core.TheoryWithKeysFs E),
      (∃ x y : E, expresses (L := Framester.Literal) x y ∧ ¬ sem_expresses x y) ∧
      ∃ x y : E, sem_expresses x y ∧ ¬ expresses (L := Framester.Literal) x y :=
  ⟨Core.Model.E, Core.Model.model,
    (by decide +kernel : ∃ x y, Core.Model.expresses x y ∧ ¬ Core.Model.sem_expresses x y),
    (by decide +kernel : ∃ x y, Core.Model.sem_expresses x y ∧ ¬ Core.Model.expresses x y)⟩

/-- **Photocopy.** A manifestation can manifest another concrete one, which `realizes` excludes, without realizing the
same information object. -/
theorem photocopy :
    ∃ (E : Type) (_ : Framester.Core.TheoryWithKeysFs E) (c p t : E),
      sem_isManifestationOf c p ∧ PhysicalObject (L := Framester.Literal) p ∧ ¬ realizes (L := Framester.Literal) c p ∧
      realizes (L := Framester.Literal) p t ∧ ¬ realizes (L := Framester.Literal) c t :=
  ⟨Core.Model.E, Core.Model.model, photocopy_of_page, page, page_text,
    (by decide +kernel : Core.Model.sem_isManifestationOf photocopy_of_page page),
    (by decide +kernel : Core.Model.PhysicalObject page), (by decide +kernel : ¬ Core.Model.realizes photocopy_of_page page),
    (by decide +kernel : Core.Model.realizes page page_text), (by decide +kernel : ¬ Core.Model.realizes photocopy_of_page page_text)⟩

/-- A manifestation of an information object need not be a realization of it. The rule that it is cannot be stated in
OWL 2 DL together with `realizes ⊑ sem:isManifestationOf`, because the property hierarchy would be cyclic. -/
theorem manifestation_of_object_not_realization :
    ∃ (E : Type) (_ : Framester.Core.TheoryWithKeysFs E) (m t : E),
      InformationObject (L := Framester.Literal) t ∧ sem_isManifestationOf m t ∧ ¬ realizes (L := Framester.Literal) m t :=
  ⟨Core.Model.E, Core.Model.model, odd_manifestation, page_text,
    (by decide +kernel : Core.Model.InformationObject page_text),
    (by decide +kernel : Core.Model.sem_isManifestationOf odd_manifestation page_text),
    (by decide +kernel : ¬ Core.Model.realizes odd_manifestation page_text)⟩

end Framester.Independence
