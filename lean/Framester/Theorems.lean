/-
  What the Framester schema (1.9.4, proposed) entails, with attention to consequences its author may not want.
  Hand-written. Every theorem holds in all models of `Framester.Core.TheoryFs`, i.e. it follows from
  the schema and the imports that can still be downloaded.
-/
import Framester.Core.Axioms

namespace Framester.Theorems

open Framester.Patterns.SignatureCp Framester.WordNet.SignatureWn Framester.FrameNet.SignatureFn
  Framester.Core.SignatureFs

universe u
variable {E : Type u} [T : Framester.Core.TheoryFs E]

/-! ### Intended consequences -/

/-- Every WordNet word sense is a projection of some frame. -/
theorem wordSense_projects_frame {x : E} (h : wn_WordSense x) :
    ∃ f, fs_unaryProjectionOf x f ∧ fs_Frame f :=
  T.fs_Sense_sub_some_fs_unaryProjectionOf_fs_Frame x (T.wn_WordSense_sub_fs_Sense x h)

/-- Every WordNet synset and word sense is a D&S concept, hence never a description or a situation. -/
theorem synset_concept {x : E} (h : wn_Synset x) : cla_Concept x :=
  T.fs_UnaryProjection_sub_cla_Concept x (T.fs_Synset_sub_fs_UnaryProjection x (T.wn_Synset_sub_fs_Synset x h))

theorem wordSense_concept {x : E} (h : wn_WordSense x) : cla_Concept x :=
  T.fs_UnaryProjection_sub_cla_Concept x (T.fs_Sense_sub_fs_UnaryProjection x (T.wn_WordSense_sub_fs_Sense x h))

/-- Hyponymy between synsets gives intensional subsumption. -/
theorem hyponym_subsumed {x y z : E} (h₁ : wn_hyponymOf x y) (h₂ : wn_hyponymOf y z) : fs_subsumedUnder x z :=
  T.fs_subsumedUnder_trans x y z (T.wn_hyponymOf_sub_fs_subsumedUnder x y h₁) (T.wn_hyponymOf_sub_fs_subsumedUnder y z h₂)

/-- A frame is never a situation. (The schema also asserts `Frame` disjoint from `FrameOccurrence`;
that axiom already follows from the D&S pattern.) -/
theorem frame_not_situation {x : E} (h : fs_Frame x) (hs : sit_Situation x) : False :=
  T.des_Description_disj_sit_Situation x (T.fs_Frame_sub_des_Description x h) hs

/-- VerbNet verb senses are frames, so they are never word senses in the WordNet sense. -/
theorem verbSense_not_wordSense {x : E} (h : vn_VerbSense x) (hw : wn_WordSense x) : False :=
  T.des_Concept_disj_des_Description x ((T.cla_Concept_def x).1 (wordSense_concept hw))
    (T.fs_Frame_sub_des_Description x (T.fs_LexicalFrame_sub_fs_Frame x
      (T.fs_SenseFrame_sub_fs_LexicalFrame x (T.vn_VerbSense_sub_fs_SenseFrame x h))))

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

/-! ### F1. Semantic roles are descriptions, and cannot be concepts

`unarySelection ⊑ unaryProjection ⊑ usesConcept`, and `usesConcept` has domain `Description`. Every
`BinaryProjection` has two unary selections. -/

theorem binaryProjection_description {x : E} (h : fs_BinaryProjection x) : des_Description x := by
  obtain ⟨⟨y, hy, _⟩, _⟩ := T.fs_BinaryProjection_sub_exactly2_fs_unarySelection x h
  exact T.des_usesConcept_domain x y (T.fs_unaryProjection_sub_des_usesConcept x y
    (T.fs_unarySelection_sub_fs_unaryProjection x y hy))

theorem F1_role_not_concept {x : E} (h : fs_SemanticRole x) (hc : cla_Concept x) : False :=
  T.des_Concept_disj_des_Description x ((T.cla_Concept_def x).1 hc)
    (binaryProjection_description (T.fs_SemanticRole_sub_fs_BinaryProjection x h))

/-- In particular for FrameNet frame elements. -/
theorem F1_frameElement_not_concept {x : E} (h : fn_FrameElement x) (hc : cla_Concept x) : False :=
  F1_role_not_concept (T.fn_FrameElement_sub_fs_SemanticRole x h) hc

/-- Unary and binary projections are disjoint, although the schema never says so. -/
theorem unary_binary_disjoint {x : E} (h₁ : fs_UnaryProjection x) (h₂ : fs_BinaryProjection x) : False :=
  T.des_Concept_disj_des_Description x ((T.cla_Concept_def x).1 (T.fs_UnaryProjection_sub_cla_Concept x h₁))
    (binaryProjection_description h₂)

/-! ### F2. `rdf:type` breaks the punning of frames

`rdf:type ⊑ hasUnaryType`, whose range is `UnaryProjection ⊑ Concept`; frames are descriptions. So
under a reading in which that axiom sees `rdf:type` triples (RDFS/OWL RL materialisation), no
resource may have a frame as its type, which is what Framester's dual frame semantics does. -/

theorem F2_no_instance_of_frame {o f : E} (h : rdf_type o f) (hf : fs_Frame f) : False :=
  T.des_Concept_disj_des_Description f
    ((T.cla_Concept_def f).1 (T.fs_UnaryProjection_sub_cla_Concept f
      (T.fs_hasUnaryType_range o f (T.rdf_type_sub_fs_hasUnaryType o f h))))
    (T.fs_Frame_sub_des_Description f hf)

/-- Likewise for semantic roles used as types. -/
theorem F2_no_instance_of_role {o r : E} (h : rdf_type o r) (hr : fs_SemanticRole r) : False :=
  F1_role_not_concept hr (T.fs_UnaryProjection_sub_cla_Concept r
    (T.fs_hasUnaryType_range o r (T.rdf_type_sub_fs_hasUnaryType o r h)))

/-! ### F3. `sameSettingAs`, corrected in 1.9.4

Up to 1.9.3 the chain was `isSettingFor ∘ hasSetting` (situation → entity → situation), which related
two situations sharing an entity. It is now `hasSetting ∘ isSettingFor`, as in DUL. -/

/-- Two entities in the setting of one situation are related by `dul:sameSettingAs`. -/
theorem F3_entities_sharing_situation {s a b : E} (ha : sit_isSettingFor s a) (hb : sit_isSettingFor s b) :
    sameSettingAs a b :=
  T.sameSettingAs_chain2 a s b ((T.sit_hasSetting_inv_sit_isSettingFor a s).2 ha) hb

/-- Co-participation implies `sameSettingAs`, and nothing else about events is needed. -/
theorem F3_coparticipation {e a b : E} (ha : par_hasParticipant e a) (hb : par_hasParticipant e b) :
    sameSettingAs a b :=
  T.cop_coparticipatesWith_sub_sameSettingAs a b (T.cop_coparticipatesWith_chain1 a e b
    ((T.par_hasParticipant_inv_par_isParticipantIn e a).1 ha) hb)

/-! ### F4. A synset's DOLCE-Zero class and DUL class are forced to be the same class

`own2dul:d0` and `own2dul:dul` are both sub-properties of the functional `ontolex:reference`. -/

theorem F4_d0_eq_dul {s c c' : E} (h : o2d_d0 s c) (h' : o2d_dul s c') : c = c' :=
  T.ontolex_reference_func s c c' (T.o2d_d0_sub_ontolex_reference s c h) (T.o2d_dul_sub_ontolex_reference s c' h')

/-- The mapped synset is also a lexical sense, besides being a lexical concept. -/
theorem F4_synset_is_sense {s c : E} (h : o2d_dul s c) : ontolex_LexicalSense s ∧ ontolex_LexicalConcept s :=
  ⟨T.ontolex_reference_domain s c (T.o2d_dul_sub_ontolex_reference s c h),
   T.wn_Synset_sub_ontolex_LexicalConcept s ((T.wnOld_Synset_def s).1 (T.o2d_dul_domain s c h))⟩

/-! ### F5. FrameNet frame-element relations collapse into mutual subsumption

`hasFERelation` is symmetric and a sub-property of the transitive `subsumes`; `excludes` and
`requires` are sub-properties of `hasFERelation`. -/

theorem F5_relation_mutual {x y : E} (h : fn_hasFERelation x y) :
    fs_subsumes x y ∧ fs_subsumes y x ∧ fs_subsumes x x :=
  have h₁ := T.fn_hasFERelation_sub_fs_subsumes x y h
  have h₂ := T.fn_hasFERelation_sub_fs_subsumes y x (T.fn_hasFERelation_symm x y h)
  ⟨h₁, h₂, T.fs_subsumes_trans x y x h₁ h₂⟩

theorem F5_excludes_mutual {x y : E} (h : fn_excludes x y) : fs_subsumes x y ∧ fs_subsumes y x :=
  have h' := F5_relation_mutual (T.fn_excludes_sub_fn_hasFERelation x y h)
  ⟨h'.1, h'.2.1⟩

/-- A sub-element subsumes its super-element, not only the other way round. -/
theorem F5_subFE_mutual {x y : E} (h : fn_hasSubFE x y) : fs_subsumes x y ∧ fs_subsumes y x :=
  have h' := F5_relation_mutual (T.fn_hasSubFE_sub_fn_hasFERelation x y h)
  ⟨h'.1, h'.2.1⟩

/-! ### F6. Anything with a FrameNet semantic type becomes a binary projection

`fn:hasSemType` (domain: frames, frame elements, lexical units) is a sub-property of
`unarySelection`, whose domain is `BinaryProjection`. -/

theorem F6_semType_binaryProjection {x t : E} (h : fn_hasSemType x t) : fs_BinaryProjection x :=
  T.fs_unarySelection_domain x t (T.fn_hasSemType_sub_fs_unarySelection x t h)

/-- And nothing can have three distinct semantic types. -/
theorem F6_at_most_two_semTypes {x a b c : E} (ha : fn_hasSemType x a) (hb : fn_hasSemType x b)
    (hc : fn_hasSemType x c) : a = b ∨ a = c ∨ b = c :=
  (T.fs_BinaryProjection_sub_exactly2_fs_unarySelection x (F6_semType_binaryProjection ha)).2 a b c
    (T.fn_hasSemType_sub_fs_unarySelection x a ha) (T.fn_hasSemType_sub_fs_unarySelection x b hb)
    (T.fn_hasSemType_sub_fs_unarySelection x c hc)

/-! ### F7. A role whose selectional type classifies something becomes a frame

`playsRoleIn` has range `Frame`, but its chain ends in `projectionOf`, which also reaches roles. -/

theorem F7_role_becomes_frame {r c e : E} (hs : fs_unarySelection r c) (he : cla_isClassifiedBy e c) :
    fs_Frame r :=
  T.fs_playsRoleIn_range e r (T.fs_playsRoleIn_chain1 e c r he
    (T.fs_unaryProjectionOf_sub_fs_projectionOf c r
      ((T.fs_unaryProjection_inv_fs_unaryProjectionOf r c).1 (T.fs_unarySelection_sub_fs_unaryProjection r c hs))))

/-! ### F8. A preposition sense has at most one word

`mprep` and `oprep` are sub-properties of `ontolex:isSenseOf`, the inverse of the inverse-functional
`ontolex:sense`. The schema's own comment allows a synset "a main word, possibly others as synonyms";
two synonyms attached by `oprep` to one sense are inferred to be the same word. -/

theorem F8_one_preposition {s w w' : E} (h : po_oprep s w) (h' : po_oprep s w') : w = w' :=
  T.ontolex_sense_ifunc w w' s
    ((T.ontolex_isSenseOf_inv_ontolex_sense s w).1 (T.po_oprep_sub_ontolex_isSenseOf s w h))
    ((T.ontolex_isSenseOf_inv_ontolex_sense s w').1 (T.po_oprep_sub_ontolex_isSenseOf s w' h'))

/-! ### F9. The preposition hierarchy, connected in 1.9.4

The preposition data use the old IRI of `parent`, now declared equivalent to Framester's. -/

theorem F9_parent_subsumed {a b : E} (h : poOld_parent a b) : fs_subsumedUnder a b :=
  T.po_parent_sub_fs_subsumedUnder a b ((T.poOld_parent_equiv_po_parent a b).1 h)

end Framester.Theorems
