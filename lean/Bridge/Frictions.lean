/-
  Friction points between DUL 4.7.1 + d0 1.8 and the DOLCE branches (basic 3.5, n-ary 4.5,
  epistemic), proved in Lean.

  Each theorem takes a *candidate* mapping axiom, one that the bridge ontology
  (`../DUL-DOLCE-bridge.ttl`) deliberately does not contain, as a hypothesis `h`, and derives that
  some class every reader expects to be inhabited becomes empty. Since `Bridge.Model` is a model of
  `Bridge.TheoryWithKeysBr` in which all those classes are inhabited, none of these candidate
  axioms is entailed by the bridge, and each would make the combined ontology incoherent.
-/

import Bridge.Axioms

namespace Bridge.Frictions

universe u v
variable {E : Type u} {L : Type v} [Bridge.TheoryBr E L]

open DUL DOLCE.Basic DOLCE.NaryRel DOLCE.Epistemic Bridge
open DUL.Signature DUL.D0.SignatureD0 DOLCE.Basic.SignatureDb DOLCE.NaryRel.SignatureDn DOLCE.Epistemic.SignatureDe

/-- **F1 (parthood).** DUL's `isPartOf` is reflexive on everything, DOLCE's `partOf` is the
(atemporal) parthood of abstracts and perdurants only. Mapping `isPartOf ⊑ db:partOf` would make
every entity an abstract or a perdurant: there would be no endurants and no qualities. The
bridge keeps only the converse, `db:partOf ⊑ isPartOf` (and `db:constantPartOf ⊑ isPartOf`). -/
theorem F1_isPartOf_sub_partOf (h : ∀ x y : E, isPartOf x y → db_partOf x y) :
    ∀ x : E, db_Abstract x ∨ db_Perdurant x :=
  fun x => DomainRangeDb.db_partOf_domain x x (h x x (PropertyCharacteristics.isPartOf_refl x))

theorem F1_no_endurant (h : ∀ x y : E, isPartOf x y → db_partOf x y) : ∀ x : E, ¬ db_Endurant x := by
  intro x hx
  rcases F1_isPartOf_sub_partOf h x with ha | hp
  · exact DisjointnessDb.db_Abstract_disj_db_Endurant x ha hx
  · exact DisjointnessDb.db_Endurant_disj_db_Perdurant x hx hp

theorem F1_no_object (h : ∀ x y : E, isPartOf x y → db_partOf x y) : ∀ x : E, ¬ Object x :=
  fun x hx => F1_no_endurant h x ((DefinitionsBr.db_Endurant_def_2 x).mpr hx)

/-- **F2 (time).** DOLCE locates endurants in time (`db:temporallyLocatedAt`), DUL's
`hasTimeInterval` has domain `Event`. The tempting `db:temporallyLocatedAt ⊑ hasTimeInterval`
makes every endurant an event, hence no endurant (and no DUL `Object`) exists. -/
theorem F2_no_endurant (h : ∀ x y : E, db_temporallyLocatedAt x y → hasTimeInterval x y) :
    ∀ x : E, ¬ db_Endurant x := by
  intro x hx
  obtain ⟨t, ht, _⟩ := TaxonomyDb.db_Endurant_sub_some_db_temporallyLocatedAt_db_TimeInterval x hx
  have hev : Event x := DomainRange.hasTimeInterval_domain x t (h x t ht)
  exact DisjointnessDb.db_Endurant_disj_db_Perdurant x hx ((DefinitionsBr.db_Perdurant_def x).mpr hev)

/-- **F3 (content).** DOLCE-epistemic `Content` is an abstract; DUL descriptions are social
objects, hence objects, which DUL keeps disjoint from abstracts. So `de:Content ⊑ Description`
empties `de:Content`. -/
theorem F3_no_content (h : ∀ x : E, de_Content x → Description x) : ∀ x : E, ¬ de_Content x := by
  intro x hx
  have hab : Abstract x := (DefinitionsBr.db_Abstract_def x).mp (TaxonomyDe.de_Content_sub_db_Abstract x hx)
  exact Disjointness.Abstract_disj_Object x hab
    (Taxonomy.SocialObject_sub_Object x (Taxonomy.Description_sub_SocialObject x (h x hx)))

/-- **F4 (social agents).** The names coincide, the classes do not: DOLCE's `SocialAgent` is
disjoint from `Society`, while DUL's `CollectiveAgent ⊑ SocialAgent`. With
`db:Society ⊑ CollectiveAgent` (in the bridge), the name-based `db:SocialAgent ⊑ SocialAgent`
would be harmless, but its converse `SocialAgent ⊑ db:SocialAgent` empties `db:Society`. The
bridge therefore maps `db:AgentiveSocialObject ≡ SocialAgent` instead. -/
theorem F4_no_society (h : ∀ x : E, SocialAgent x → db_SocialAgent x) : ∀ x : E, ¬ db_Society x :=
  fun x hx => DisjointnessDb.db_SocialAgent_disj_db_Society x
    (h x (Taxonomy.CollectiveAgent_sub_SocialAgent x (TaxonomyBr.db_Society_sub_CollectiveAgent x hx))) hx

/-- **F5 (situations).** DOLCE-n-ary reified relationships are not particulars. Reading DUL
situations as reified relationships (`Situation ⊑ dn:ReifiedRelationship`, the converse of the
bridge axiom) would push every DUL situation out of DOLCE's particulars: no situation could be an
endurant, perdurant or quality, which DUL leaves open. -/
theorem F5_situation_not_particular (h : ∀ x : E, Situation x → dn_ReifiedRelationship x) :
    ∀ x : E, Situation x → ¬ db_Particular x :=
  fun x hs hp => DisjointnessDn.db_Particular_disj_dn_ReifiedRelationship x hp (h x hs)

end Bridge.Frictions
