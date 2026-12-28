/-
  What the Framester schema (1.9.5) entails, joined to DUL 4.6 and d0. Hand-written. Every
  theorem holds in all models of `Framester.Core.TheoryFs`. The labels F1-F9 are the findings about
  version 1.9.3; `Independence.lean` shows which of the old consequences are gone.
-/
import Framester.Core.Axioms

namespace Framester.Theorems

open DUL.Signature Framester.Patterns.SignatureCp Framester.WordNet.SignatureWn
  Framester.FrameNet.SignatureFn Framester.Core.SignatureFs

universe u
variable {E : Type u} [T : Framester.Core.TheoryFs E]
local notation "Lit" => Framester.Literal

/-! ### Lexical resources -/

/-- Every WordNet word sense is a projection of some frame. -/
theorem wordSense_projects_frame {x : E} (h : wn_WordSense x) :
    ∃ f, fs_unaryProjectionOf x f ∧ fs_Frame f :=
  T.fs_Sense_sub_some_fs_unaryProjectionOf_fs_Frame x (T.wn_WordSense_sub_fs_Sense x h)

/-- Every WordNet synset and word sense is a DUL concept. -/
theorem synset_concept {x : E} (h : wn_Synset x) : Concept (L := Lit) x :=
  T.fs_UnaryProjection_sub_Concept x (T.fs_Synset_sub_fs_UnaryProjection x (T.wn_Synset_sub_fs_Synset x h))

theorem wordSense_concept {x : E} (h : wn_WordSense x) : Concept (L := Lit) x :=
  T.fs_UnaryProjection_sub_Concept x (T.fs_Sense_sub_fs_UnaryProjection x (T.wn_WordSense_sub_fs_Sense x h))

/-- Hyponymy between synsets gives intensional subsumption. -/
theorem hyponym_subsumed {x y z : E} (h₁ : wn_hyponymOf x y) (h₂ : wn_hyponymOf y z) : fs_subsumedUnder x z :=
  T.fs_subsumedUnder_trans x y z (T.wn_hyponymOf_sub_fs_subsumedUnder x y h₁) (T.wn_hyponymOf_sub_fs_subsumedUnder y z h₂)

/-! ### Subsumptions that HermiT infers and the schema does not assert

(With `binaryProjection_description` below, these were all of them for 1.9.3 and the imports then available.) -/

theorem perspectivalFrame_frame {x : E} (h : fs_PerspectivalFrame x) : fs_Frame x := by
  obtain ⟨y, hy, _⟩ := (T.fs_PerspectivalFrame_def x).1 h
  exact T.fs_perspectiveOn_domain x y hy

theorem senseRelation_sense {x : E} (h : ontolex_SenseRelation x) : ontolex_LexicalSense x := by
  obtain ⟨⟨y, hy, _⟩, _⟩ := T.ontolex_SenseRelation_sub_exactly2_ontolex_relates_ontolex_LexicalSense x h
  exact T.ontolex_relates_domain x y hy.1

theorem wordExpression_expression {x : E} (h : fs_WordExpression x) : sem_Expression x := by
  obtain ⟨y, hy, _⟩ := T.fs_WordExpression_sub_some_sem_expresses_fs_Sense x h
  exact T.sem_expresses_domain x y hy

theorem annotationSet_informationEntity {x : E} (h : fn_AnnotationSet x) : sem_InformationEntity x := by
  obtain ⟨y, hy, _⟩ := T.fn_AnnotationSet_sub_some_fn_annotationSetLU_fn_LexUnit x h
  exact T.sem_hasInterpretant_domain x y (T.fn_annotationSetLU_sub_sem_hasInterpretant x y hy)

theorem layer_reference {x : E} (h : fn_Layer x) : sem_Reference x := by
  obtain ⟨y, hy, _⟩ := T.fn_Layer_sub_some_fn_hasLabel_fn_Label x h
  exact T.sem_isDenotedBy_domain x y (T.fn_hasLabel_sub_sem_isDenotedBy x y hy)

/-! ### Projective semantics: roles and frames are both concepts and descriptions

DUL does not make `Concept` and `Description` disjoint (the pattern `description.owl` did, which
produced F1 and F2 in version 1.9.3). -/

/-- **F1.** A semantic role is a concept and also a description: it uses its selectional types. -/
theorem role_concept_and_description {x : E} (h : fs_SemanticRole x) :
    Concept (L := Lit) x ∧ Description (L := Lit) x := by
  refine ⟨T.fs_SemanticRole_sub_Concept x h, ?_⟩
  obtain ⟨y, hy, _⟩ := T.fs_SemanticRole_sub_some_fs_unarySelection_fs_SemanticType x h
  exact T.usesConcept_domain x y (T.fs_unaryProjection_sub_usesConcept x y (T.fs_unarySelection_sub_fs_unaryProjection x y hy))

/-- **F2.** If a frame is the `rdf:type` of something, it is a classifier as well as a relation. -/
theorem frame_as_type {o f : E} (h : rdf_type o f) (hf : fs_Frame f) :
    Concept (L := Lit) f ∧ fs_UnaryProjection f ∧ Description (L := Lit) f :=
  have hu := T.fs_hasUnaryType_range o f (T.rdf_type_sub_fs_hasUnaryType o f h)
  ⟨T.fs_UnaryProjection_sub_Concept f hu, hu, T.fs_Frame_sub_Description f hf⟩

/-- A role's selectional types are projections of the role, hence concepts it uses. -/
theorem selection_projection {r c : E} (h : fs_unarySelection r c) :
    fs_projectionOf c r ∧ usesConcept (L := Lit) r c :=
  have hp := T.fs_unarySelection_sub_fs_unaryProjection r c h
  ⟨T.fs_unaryProjectionOf_sub_fs_projectionOf c r ((T.fs_unaryProjection_inv_fs_unaryProjectionOf r c).1 hp),
    T.fs_unaryProjection_sub_usesConcept r c hp⟩

/-- An entity classified by a role plays a role in the role's frame. -/
theorem role_plays {r f e : E} (hr : fs_semanticRoleOf r f) (he : isClassifiedBy (L := Lit) e r) : fs_playsRoleIn e f :=
  T.fs_playsRoleIn_chain1 e r f he hr

/-! ### F3. `sameSettingAs`, now taken from DUL -/

/-- Two entities in the setting of one situation are related by `dul:sameSettingAs`. -/
theorem F3_entities_sharing_situation {s a b : E} (ha : isSettingFor (L := Lit) s a) (hb : isSettingFor (L := Lit) s b) :
    sameSettingAs (L := Lit) a b :=
  T.sameSettingAs_chain1 a s b ((T.hasSetting_inv_isSettingFor a s).2 ha) hb

/-- Two participants of one event co-participate, which Framester places under `sameSettingAs`. -/
theorem F3_coparticipation {e a b : E} (ha : hasParticipant (L := Lit) e a) (hb : hasParticipant (L := Lit) e b) :
    coparticipatesWith (L := Lit) a b ∧ sameSettingAs (L := Lit) a b :=
  have h := T.coparticipatesWith_chain1 a e b ((T.hasParticipant_inv_isParticipantIn e a).1 ha) hb
  ⟨h, T.coparticipatesWith_sub_sameSettingAs a b h⟩

/-! ### F4. What remains of the OntoLex reading of synset mappings

`own2dul:d0` is no longer under the functional `ontolex:reference`; `own2dul:dul` still is. -/

/-- A synset has at most one DUL class. -/
theorem F4_dul_unique {s c c' : E} (h : o2d_dul s c) (h' : o2d_dul s c') : c = c' :=
  T.ontolex_reference_func s c c' (T.o2d_dul_sub_ontolex_reference s c h) (T.o2d_dul_sub_ontolex_reference s c' h')

/-- A synset with a DUL class is a lexical sense, besides being a lexical concept. -/
theorem F4_synset_is_sense {s c : E} (h : o2d_dul s c) : ontolex_LexicalSense s ∧ ontolex_LexicalConcept s :=
  ⟨T.ontolex_reference_domain s c (T.o2d_dul_sub_ontolex_reference s c h),
   T.wn_Synset_sub_ontolex_LexicalConcept s ((T.wnOld_Synset_def s).1 (T.o2d_dul_domain s c h))⟩

/-! ### F9. The preposition hierarchy, connected in 1.9.4 -/

theorem F9_parent_subsumed {a b : E} (h : poOld_parent a b) : fs_subsumedUnder a b :=
  T.po_parent_sub_fs_subsumedUnder a b ((T.poOld_parent_equiv_po_parent a b).1 h)

/-! ### The two notions of information entity (`sem:InformationEntity ≡ dul:InformationEntity`, final 1.9.4) -/

/-- Every DUL information entity (so every information object and realization) is a semiotic expression or a
manifestation. -/
theorem informationEntity_expression_or_manifestation {x : E} (h : InformationEntity (L := Lit) x) :
    sem_Expression x ∨ sem_Manifestation x :=
  (T.sem_InformationEntity_def x).1 ((T.sem_InformationEntity_def_3 x).2 h)

/-- Every DUL information entity denotes a reference or has a meaning as interpretant: there is no meaningless
information object. -/
theorem informationEntity_meaningful {x : E} (h : InformationEntity (L := Lit) x) :
    (∃ r, sem_denotes x r ∧ sem_Reference r) ∨ ∃ m, sem_hasInterpretant x m ∧ sem_Meaning m :=
  (T.sem_InformationEntity_def_2 x).1 ((T.sem_InformationEntity_def_3 x).2 h)

/-- In the other direction, expressions, and what evokes a frame, are DUL information entities. -/
theorem expression_informationEntity {x : E} (h : sem_Expression x) : InformationEntity (L := Lit) x :=
  (T.sem_InformationEntity_def_3 x).1 (T.sem_Expression_sub_sem_InformationEntity x h)

theorem evoker_informationEntity {x f : E} (h : fs_evokes x f) : InformationEntity (L := Lit) x :=
  (T.sem_InformationEntity_def_3 x).1 (T.fs_evokes_domain x f h)

/-! ### The notions below it, aligned in 1.9.5 -/

/-- The information objects of DUL are the semiotic expressions, and each expresses a meaning. -/
theorem informationObject_iff_expression {x : E} :
    InformationObject (L := Lit) x ↔ ∃ m, sem_expresses x m ∧ sem_Meaning m :=
  (T.InformationObject_def x).trans (T.sem_Expression_def x)

/-- **Mutual dependence.** Every information object has a manifestation, which is a realization of some information
object, and every realization realizes an information object. The manifestation of the first need not realize it
(`Independence.object_without_realization`). -/
theorem object_realization_dependence {x : E} :
    (InformationObject (L := Lit) x → ∃ y, sem_isManifestationOf y x ∧ InformationRealization (L := Lit) y) ∧
    (InformationRealization (L := Lit) x → ∃ y, realizes (L := Lit) x y ∧ InformationObject (L := Lit) y) := by
  refine ⟨fun h => ?_, T.InformationRealization_sub_some_realizes_InformationObject x⟩
  obtain ⟨y, hy, hm⟩ := T.sem_Expression_sub_some_sem_hasManifestation_sem_Manifestation x ((T.InformationObject_def x).1 h)
  exact ⟨y, (T.sem_hasManifestation_inv_sem_isManifestationOf x y).1 hy, (T.InformationRealization_def y).2 hm⟩

/-- DUL's information entities are exactly the information objects and the realizations, as in `semiotics.owl`. DUL alone
states only one inclusion. -/
theorem informationEntity_iff {x : E} :
    InformationEntity (L := Lit) x ↔ InformationObject (L := Lit) x ∨ InformationRealization (L := Lit) x :=
  (T.sem_InformationEntity_def_3 x).symm.trans ((T.sem_InformationEntity_def x).trans
    (or_congr (T.InformationObject_def x).symm (T.InformationRealization_def x).symm))

/-- `realizes` data can be queried with `sem:isManifestationOf`, the more general relation. -/
theorem realizes_manifestation {x y : E} (h : realizes (L := Lit) x y) : sem_isManifestationOf x y :=
  T.realizes_sub_sem_isManifestationOf x y h

/-- **Transposition.** A manifestation of a manifestation, such as a photocopy of a page, denotes what the page denotes,
and realizes some information object, not necessarily the same (`Independence.photocopy`). -/
theorem transposition {x y : E} (h : sem_isManifestationOf x y) :
    (∀ r, sem_denotes y r → sem_denotes x r) ∧ ∃ t, realizes (L := Lit) x t ∧ InformationObject (L := Lit) t :=
  ⟨fun r => T.sem_denotes_chain1 x y r h, T.InformationRealization_sub_some_realizes_InformationObject x
    ((T.InformationRealization_def x).2 (T.sem_isManifestationOf_domain x y h))⟩

/-- **The sign function.** A linguistic act is a DUL situation, the setting for an information object, a realization, a
meaning, a reference and an agent. -/
theorem linguisticAct_corners {a : E} (h : sem_LinguisticAct a) :
    Situation (L := Lit) a ∧
    (∃ x, isSettingFor (L := Lit) a x ∧ InformationObject (L := Lit) x) ∧
    (∃ x, isSettingFor (L := Lit) a x ∧ InformationRealization (L := Lit) x) ∧
    (∃ x, isSettingFor (L := Lit) a x ∧ sem_Meaning x) ∧
    (∃ x, isSettingFor (L := Lit) a x ∧ sem_Reference x) ∧
    ∃ x, isSettingFor (L := Lit) a x ∧ Agent (L := Lit) x := by
  have s : ∀ x, sit_isSettingFor a x → isSettingFor (L := Lit) a x := fun x => (T.sit_isSettingFor_equiv_isSettingFor a x).1
  obtain ⟨e, he, he'⟩ := T.sem_LinguisticAct_sub_some_sit_isSettingFor_sem_Expression a h
  obtain ⟨m, hm, hm'⟩ := T.sem_LinguisticAct_sub_some_sit_isSettingFor_sem_Manifestation a h
  obtain ⟨n, hn, hn'⟩ := T.sem_LinguisticAct_sub_some_sit_isSettingFor_sem_Meaning a h
  obtain ⟨r, hr, hr'⟩ := T.sem_LinguisticAct_sub_some_sit_isSettingFor_sem_Reference a h
  obtain ⟨g, hg, hg'⟩ := T.sem_LinguisticAct_sub_some_sit_isSettingFor_agr_Agent a h
  exact ⟨(T.sit_Situation_def a).1 (T.sem_LinguisticAct_sub_sit_Situation a h),
    ⟨e, s e he, (T.InformationObject_def e).2 he'⟩, ⟨m, s m hm, (T.InformationRealization_def m).2 hm'⟩,
    ⟨n, s n hn, hn'⟩, ⟨r, s r hr, hr'⟩, ⟨g, s g hg, (T.agr_Agent_def g).1 hg'⟩⟩

end Framester.Theorems
