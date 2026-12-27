/-
  What the Framester schema (1.9.4, proposed) entails, joined to DUL 4.5 and d0. Hand-written. Every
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

/-- **F7.** Whatever satisfies a selectional type of a role plays a role in that role, which is
therefore a (projected) frame. `Projective.selection_need_not_play` shows that this is stronger than
what a constraint on values warrants. -/
theorem selection_plays {r c e : E} (hs : fs_unarySelection r c) (he : isClassifiedBy (L := Lit) e c) :
    fs_playsRoleIn e r ∧ fs_Frame r :=
  have h := T.fs_playsRoleIn_chain1 e c r he (selection_projection hs).1
  ⟨h, T.fs_playsRoleIn_range e r h⟩

/-- An entity classified by a role plays a role in the role's frame. -/
theorem role_plays {r f e : E} (hr : fs_semanticRoleOf r f) (he : isClassifiedBy (L := Lit) e r) : fs_playsRoleIn e f :=
  T.fs_playsRoleIn_chain1 e r f he (T.fs_binaryProjectionOf_sub_fs_projectionOf r f
    (T.fs_semanticRoleOf_sub_fs_binaryProjectionOf r f hr))

/-! ### Roles cannot yet classify whatever entity

DUL has `Object ⊑ ∀ isClassifiedBy.Role` and `Role ⊑ ∀ classifies.Object`. So as soon as a Framester
role (or type) classifies one object, it is a DUL role, and can classify only objects. -/

theorem classifying_an_object_makes_a_role {r o : E} (ho : Object (L := Lit) o) (h : isClassifiedBy (L := Lit) o r) :
    Role (L := Lit) r :=
  T.Object_sub_only_isClassifiedBy_Role o ho r h

/-- No role can be played by an object in one situation and by an event in another. -/
theorem no_role_for_object_and_event {r o e : E} (ho : Object (L := Lit) o) (he : Event (L := Lit) e)
    (h₁ : isClassifiedBy (L := Lit) o r) (h₂ : isClassifiedBy (L := Lit) e r) : False :=
  T.Event_disj_Object e he (T.Role_sub_only_classifies_Object r (classifying_an_object_makes_a_role ho h₁) e
    ((T.classifies_inv_isClassifiedBy r e).2 h₂))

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

end Framester.Theorems
