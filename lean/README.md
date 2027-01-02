# DUL 4.7.1, DOLCE-Zero 1.8, Framester 1.9.5, CLO 8.7 and ArCo Core 2.0 in Lean 4

A Lean 4 translation of `../DUL.owl` (DOLCE+DnS Ultralite 4.7.1) and `../d0.owl` (DOLCE-Zero 1.8,
as an extension of DUL). It includes kernel-checked finite models, derived theorems,
non-entailments, and two Lean-only mereology axioms.

The project uses Lean 4.33.0 and only Lean's core library, with no Mathlib. A clean `lake build`
takes about 20 minutes, almost all of it spent checking the models. On a machine with 16 GB of
memory or less, build the large models one at a time: `DUL.Model`, `DUL.D0.Model`, then
`Bridge.Model.Defs`, `Bridge.Model.Axioms1` … `Axioms11`, and `CLO.Model.Axioms5` … `Axioms8`, then `lake build`. To build only Framester or only the
Core Legal Ontology, run `lake build Framester` or `lake build CLO` (the latter takes about 5 minutes). `lake build ArCo` takes about 4 minutes.

The same pipeline also translates three DOLCE branch modules (DOLCE-basic, n-ary relations,
epistemic) and a draft DUL–DOLCE alignment; see [DOLCE branches and the bridge](#dolce-branches-and-the-dul-dolce-bridge).
It also translates the [Framester schema](#framester-schema-194) with its lexical vocabularies, and the
[Core Legal Ontology](#core-legal-ontology-87) with its two extensions.

## What is translated

| | DUL 4.7.1 | d0 1.8 |
|---|---|---|
| Classes | 82 | 10 (prefixed `d0_`) |
| Object properties | 126 | 2 |
| Data properties | 5 | 0 |
| Logical axioms (6 keys included) | 673 | 23 |

The translation uses the standard first-order reading of OWL 2 Direct Semantics. Each axiom is
one named field, and its docstring gives the axiom in OWL functional syntax. Labels and comments
are kept as docstrings on the vocabulary. The theories are typeclasses, not global `axiom`s:

```lean
class DUL.Theory (E : Type u) (L : outParam (Type v)) extends Taxonomy E L, Definitions E L, ...
class DUL.D0.TheoryD0 (E : Type u) (L : outParam (Type v)) extends DUL.Theory E L, TaxonomyD0 E L, ...
```

So every theorem is proved for an arbitrary model, and Lean's own logic gains no axioms.

**HasKey.** In OWL, `HasKey` applies only to named individuals. That covers DUL's six
3-place keys, on `Parthood`, `BeingAt`, `Classification` and the three Attribution classes. Lean has no notion of "named", so its first-order
reading applies to all elements and is strictly stronger. These keys are therefore kept apart, in
`TheoryWithKeys` and `TheoryWithKeysD0`. All models below satisfy the keyed theories, so every
positive result also holds for the weaker OWL reading.

**DUL 4.7.1 (30 Dec 2026).** An agent can conceptualize a situation as well as a social object
(`EpistemicCausal.Independence.false_situation`).

**DUL 4.7 (29 Dec 2026).** A physical or social attribute can be the region of a quality, not only of an object. With the
axiom of 4.6 no quality could have a `PhysicalAttribute` as its region; now such a quality is a quality of some physical
object (`DUL/QualityRegion.lean`). `isPropertPartOf` is renamed `isProperPartOf`, and the old name is kept as an
equivalent property, read here as two sub-property axioms. See `../RELEASE_NOTES.md`.

**DUL 4.6 (27 Dec 2026).** Two universal restrictions are gone. Without `Object ⊑ ∀isClassifiedBy.Role`, one
concept can classify entities of any kind (`Framester.Independence.role_of_object_and_event`). Without
`Region ⊑ ∀overlaps.Region`, a region can overlap an object (`Framester.Independence.object_overlaps_region`);
up to 4.5 that was impossible. `Classification` now has its own properties and key (`includesEntity`,
`includesConcept`, `includesTime`), and the chain `isEntityIncludedIn ∘ includesConcept ⊑ isClassifiedBy`
derives the binary relation from it: `isClassifiedBy` means "classified at some time".

**DUL 4.5 (Dec 2026).** `../DUL.owl` includes the Attribution pattern (`Attribution`,
`IndividualAttribution`, `DimensionalAttribution`, `includesAttribute`), keyed on
`includesEntity includesAttribute includesTime`. The projection properties (`includesTime`,
`includesAttribute`, `includesEvent`, `includesObject`, `includesPlace`, `includesPart`, ...) now sit
directly under `isSettingFor` rather than under `includesEntity`, which removes the key collapse
found in the earlier draft (see `Bridge.Independence.F6_resolved`). `includesPart` and
`includesWhole` gain inverses, and `isAttributeIncludedIn` is new.

## Results (all kernel-checked)

| Result | Where |
|---|---|
| DUL 4.7.1 is consistent, and all 82 classes are satisfiable together in one 91-element model | `DUL.consistent`, `DUL.satisfiable_*`, `DUL/Model.lean` |
| DUL 4.7.1 + d0 is consistent, and all 92 classes are satisfiable together in one 103-element model | `DUL.D0.consistent`, `DUL.D0.satisfiable_*`, `DUL/D0/Model.lean` |
| HermiT-inferred subsumptions not asserted in DUL: `Entity ≡ Thing`, `Transition ⊑ TimeIndexedRelation` (now via `includesTime ⊑ includesEntity ⊑ isSettingFor`), `WorkflowExecution ⊑ PlanExecution`, `ObjectAggregate ⊑ Object` | `DUL/Theorems.lean` |
| Quality-Region pattern: a cup, its individual colour and the region red, with red both the cup's and the colour's region, is possible in 4.7; the 4.6 axiom excluded it | `DUL/QualityRegion.lean` |
| Other DUL entailments: every agent participates in an event, and more | `DUL/Theorems.lean` |
| d0 entailments: `Task ⊑ d0:Event`, `Situation ⊑ d0:Eventuality`, `d0:System ⊑ d0:CollectiveEntity`, `d0:CollectiveEntity ⊑ Object` | `DUL/D0/Theorems.lean` |
| d0 polysemy: d0 classes contain members from DUL categories that DUL declares disjoint. Examples: `d0:Eventuality` ∩ `Object` and ∩ `Event`, `d0:Location` ∩ `Abstract` and ∩ `Object`, `d0:Characteristic` ∩ `Abstract` and ∩ `Quality`, `d0:Activity` ∩ `Event` and ∩ `Object`. Each is shown consistent in the DUL + d0 model. | `DUL.D0Model.*` in `DUL/D0/Theorems.lean` |
| Not entailed by DUL: `hasProperPart` irreflexivity and `hasPart` antisymmetry (2-element countermodel) | `DUL/Independence.lean` |
| Lean-only extensions: `hasProperPart` irreflexive and `hasPart` antisymmetric. Both are consistent with DUL and with DUL + d0, and every class stays satisfiable. They imply that `hasPart` is a partial order and `hasProperPart` is asymmetric. | `DUL/Extensions.lean`, `DUL/ExtensionsSat.lean` |
| `associatedWithClosure`: the symmetric-transitive closure, available as a definition rather than an axiom | `DUL/Extensions.lean` |

`#print axioms` for these results lists only `propext` and `Quot.sound`. No proof uses `sorry`,
`Classical.choice` or `native_decide`, so Lean's compiler is not part of what you have to trust.

## DOLCE branches and the DUL-DOLCE bridge

`../dolce-branches/` holds copies of `DOLCEbasic.owl` (3.5), `DOLCEnaryRel.owl` (4.5) and
`DOLCEepistemic.owl` from appliedontolab/DOLCE. `../DUL-DOLCE-bridge.ttl` is a draft alignment
ontology: 43 axioms (12 equivalences, 7 subclass axioms, 21 subproperty axioms, 3 property chains)
that import DUL, d0 and DOLCE-epistemic and add no vocabulary.

| | DOLCE-basic | n-ary relations | epistemic | bridge |
|---|---|---|---|---|
| Lean prefix / class suffix | `db_` / `Db` | `dn_` / `Dn` | `de_` / `De` | / `Br` |
| Classes | 39 | 19 | 14 | 0 |
| Object properties | 17 | 24 | 14 | 0 |
| Logical axioms | 187 | 232 | 92 | 40 |

Theories: `DOLCE.Basic.TheoryDb E`, `DOLCE.NaryRel.TheoryDn E` (extends basic),
`DOLCE.Epistemic.TheoryDe E` (extends n-ary), `Bridge.TheoryBr E L` (extends `DUL.D0.TheoryD0`
and `DOLCE.Epistemic.TheoryDe`), `Bridge.TheoryWithKeysBr` (with DUL's keys).

| Result (kernel-checked, only `propext` and `Quot.sound`) | Where |
|---|---|
| DOLCE-basic is consistent, all 39 classes satisfiable together (59 elements) | `DOLCE.Basic.consistent`, `DOLCE.Basic.satisfiable_*` |
| + n-ary relations: 58 classes, 95 elements | `DOLCE.NaryRel.consistent`, `satisfiable_*` |
| + epistemic: 72 classes, 120 elements | `DOLCE.Epistemic.consistent`, `satisfiable_*` |
| DUL + d0 + the three DOLCE modules + the bridge (1250 axioms) is consistent, all 164 classes satisfiable together (325 elements, including a two-roses scenario: two qualities with the same region at the same time) | `Bridge.consistent`, `Bridge.satisfiable_*` |
| Bridge entailments: DOLCE reified participation gives DUL participation; every concept that `de:constantClassification`-classifies something is a DUL `Role`; reified relationships satisfy a DUL `Description` and are never `Object`s; `dn:ReifiedTemporalisedRelationship ⊑ TimeIndexedRelation` | `Bridge/Theorems.lean` |
| Frictions: each of five tempting mappings (`isPartOf ⊑ db:partOf`, `db:temporallyLocatedAt ⊑ hasTimeInterval`, `de:Content ⊑ Description`, `SocialAgent ⊑ db:SocialAgent`, `Situation ⊑ dn:ReifiedRelationship`) empties a class or excludes situations from DOLCE particulars; none of the five is entailed by the bridge | `Bridge/Frictions.lean`, `Bridge/Independence.lean` |
| Attribution (DUL Dec 2026): `DimensionalAttribution` hosts DOLCE's time-indexed qualia (`dn:RRelTempQuale`); `de:Content ⊑ Abstract` and `db:temporallyLocatedAt ⊑ isObservableAt` are entailed | `Bridge/Theorems.lean` (T6–T8) |
| DUL keys give DOLCE an identity criterion for time-indexed qualia: same quality, region and time imply the same `dn:RRelTempQuale` | `Bridge.Theorems.T9_quale_identity` |
| The key collapse of the earlier draft is gone: the joint model has two distinct qualia of two distinct qualities sharing region and time | `Bridge.Independence.F6_resolved` |
| DOLCE-epistemic: `BCNProperty ⊑ ¬∃bcnProperty.⊤` | `DOLCE/Theorems.lean` |

**Reasoner cross-check.** HermiT 1.3.8 (the version bundled with owlready2 0.51) reports
`db:Endurant`, `db:Perdurant` and `db:Quality` unsatisfiable in DOLCE-basic. That is wrong:
`DOLCE.Basic.satisfiable_*` exhibits a model. A 13-axiom subset that triggers the bug is in
`tools/reasoners/hermit138-core.owl`; it involves `SubObjectPropertyOf(... ObjectInverseOf(...))`
together with transitivity, and the bug disappears when the inverse is replaced by a named
property. HermiT 1.4.5.519 and Openllet 2.6.5 (`tools/reasoners/`, Maven) find DOLCE-basic and
the three modules merged consistent with no unsatisfiable class, in agreement with Lean.

**Checking larger models.** The bridge model has 325 elements, and in our measurements Lean's kernel
spent about 0.2–0.3 ms per iteration of an inner loop that depends on the enclosing loop variable, so checks that
range over all pairs (`n²` ≈ 100,000 steps) become slow. `DOLCE/Kit.lean` therefore stores each
property as a list of rows, walks rows with literal indices from `List.range n`, and checks
inverses, symmetry, asymmetry, chains and `range ⊑ ∃` over the edges only, using an edge list per
row as a witness (`row = orAll edges`). Generated model files are split into a `Defs` module and
chunks of 120 axioms, so a failing chunk can be rebuilt on its own.

## Framester schema 1.9.5

`../framester/` holds the schema with the changes agreed with its author (see its README) and all its
imports except `babelnet.org/rdf/`, which cannot be downloaded. `Framester.Core.TheoryFs E` is the whole
import closure, over DUL 4.7.1 and d0:

| Module | Suffix, prefixes | Axioms |
|---|---|---|
| `Framester.Patterns` (semiotics, with the situation pattern it imports) | `Cp`: `sem_ sit_ agr_` | 56 |
| `Framester.Skos` | `Sk`: `skos_` | 42 |
| `Framester.WordNet` | `Wn`: `wn_` | 188 |
| `Framester.FrameNet` | `Fn`: `fn_` | 497 |
| `Framester.Lexica` (VerbNet, Preposition Project, OntoWordNet-to-DUL, PropBank, MetaNet) | `Lx`: `vn_ poOld_ o2d_ pb_ mn_` | 189 |
| `Framester.Core` (the schema itself, with OntoLex, Lemon and BabelNet terms) | `Fs`: `fs_ ontolex_ lemon_ bn_ trope_ po_` | 410 |
| Total, besides DUL and d0: 130 classes, 257 object and 69 data properties | | 1382 |

`...Old_` marks ontologydesignpatterns.org IRIs that the schema equates with its w3id.org ones.
Data values live in `Framester.Literal`, where the datatypes are definitions with disjoint value
spaces. `subPropertyOf owl:topObjectProperty` axioms say nothing and are skipped.
`rdf:type` and `owl:Class`, which the schema uses as an ordinary property and class, become the
ordinary predicates `rdf_type` and `owl_Class`; this use is outside OWL 2 DL. The 415 preposition
types and topics are data over the theory (`Framester.PrepData.TheoryPrep`); the PropBank and MetaNet
individuals are not translated.

| Result (kernel-checked, only `propext` and `Quot.sound`) | Where |
|---|---|
| The schema with its imports, DUL 4.7.1 (with keys) and d0 is consistent, all 222 classes satisfiable together (272 elements) | `Framester.Core.consistent`, `satisfiable_*` |
| It stays consistent with the 415 preposition individuals (names may co-denote, as in OWL) | `Framester.PrepData.consistent` |
| A semantic role is both a concept and a description; a frame used as an `rdf:type` too | `role_concept_and_description`, `frame_as_type`, `Independence.dual_frame` |
| A role's selections are projections of it, but satisfying one is not playing the role | `selection_projection`, `Independence.selection_does_not_play` |
| One role can classify an object and an event (since DUL 4.6) | `Independence.role_of_object_and_event` |
| Playing a role at a time, stated as a `Classification`, implies `playsRoleIn`; the time interval and the role are not classified by it | `TimeIndexed.playsRoleIn_of_at`, `Independence.buyer_at_a_time` |
| All entities included in one `Classification` are classified by all its concepts, so it should include one of each | `TimeIndexed.classification_crosses` |
| `sem:InformationEntity ≡ dul:InformationEntity` (final 1.9.4): every DUL information entity is an expression or a manifestation, and denotes a reference or has a meaning | `informationEntity_expression_or_manifestation`, `informationEntity_meaningful` |
| `InformationObject ≡ sem:Expression`, `InformationRealization ≡ sem:Manifestation`, `InformationObject ⊑ ∃isRealizedBy.InformationRealization` (1.9.5): information objects and realizations depend on each other, and `InformationEntity` is exactly their union; DUL alone states neither in full | `informationObject_iff_expression`, `object_realization_dependence`, `informationEntity_iff` |
| `realizes ⊑ sem:isManifestationOf` (1.9.5): the semiotic relation also covers the transposition of a concrete information into another. A photocopy of a page denotes what the page denotes and realizes some information object, not necessarily the same | `realizes_manifestation`, `transposition`, `Independence.photocopy` |
| A manifestation of an information object need not realize it; that rule would make the property hierarchy cyclic, outside OWL 2 DL | `Independence.manifestation_of_object_not_realization` |
| A linguistic act is a DUL situation, the setting for an information object, a realization, a meaning, a reference and an agent | `linguisticAct_corners` |
| `dul:expresses` and `sem:expresses` are not aligned extensionally, only linked by `skos:closeMatch` (left out of the Lean theory, as it relates the properties as individuals) | `Independence.expresses_not_aligned` |
| The findings on 1.9.3 that are resolved: F1–F9 and A2 | `Framester/Independence.lean`, `F3_*`, `F9_*` |

`Framester/Projective.lean` states the projective semantics on relations, independently of the OWL schema:

| Result | Where |
|---|---|
| Projections of projections are projections (the schema does not say so: `Independence.projectionOf_not_transitive`) | `proj_proj`, `isProjection_trans` |
| Two different frames can agree on every proper projection, so a frame is more than its roles | `frame_not_determined_by_projections` |
| Satisfying a role's selection does not imply playing the role | `selection_need_not_play` |
| A selection is a projection of the frame's *admissible* tuples; of its actual tuples only if all its instances play the role | `selection_projection_of_admissible`, `selection_eq_projection_iff` |

HermiT 1.4.5 also finds the closure with DUL 4.7.1 and d0 consistent, with no unsatisfiable class, and
`tools/check_intended.py` checks 41 intended readings with it.

## Core Legal Ontology 8.7

`../clo/` holds copies of the three files of [corelegalontology](https://github.com/aldogangemi/corelegalontology),
with the changes decided by its author on 28 December 2026 after the first verification (of 8.6). CLO asks for DUL 4.3; here it
is checked against DUL 4.7.1.

| Module | Suffix, prefix | Classes | Object properties | Axioms |
|---|---|---|---|---|
| `CLO.Core` (corelegal.owl 8.7) | `Cl`, `clo_` | 53 | 2 | 127 |
| `CLO.Positions` (normativepositions.owl 8.2) | `Np`, `np_` | 10 | 33 | 148 |
| `CLO.Ili` (legalili.owl 8.3) | `Li`, `lili_` | 9 | 0 | 13, plus 29 individuals in `CLO.IliData` |

`CLO.TheoryClo` joins them with DUL and d0; `CLO.TheoryWithKeysClo` adds DUL's keys.

| Result (kernel-checked, only `propext` and `Quot.sound`) | Where |
|---|---|
| All three modules with DUL 4.7.1 (with keys) and d0 are consistent, all 164 classes satisfiable together (244 elements) | `CLO.consistent`, `CLO.satisfiable_*` |
| The 29 ILI individuals can be added, and are all distinct: the file says so within functions and within assets, and no function is an asset | `IliData.consistent`, `IliData.fn_ne_asset` |
| A human being can be the single agent, the rational agent and the legal subject of a consciousness evidence | `Independence.single_human_subject` |
| A regulative norm that defines a legal concept is constitutive; a regulative norm need not be | `Theorems.regulative_defining_is_constitutive`, `Independence.regulative_not_constitutive` |
| Two axioms are redundant: `LegalConcept ⊑ ∃isConceptUsedIn.LegalNorm`, `LegalRole ⊑ ∃isDefinedIn.LegalDefinition` | `Theorems.concept_used_redundant`, `role_defined_redundant` |

**Positions.** Roles have attitudes towards tasks, a role is assigned the positions that define those tasks, and the legal subjects
it classifies hold them:

    hasRightTowards ∘ isDefinedIn ∘ isRightSelf ⊑ isAssignedPosition        (and so for the other eight kinds)
    isClassifiedBy ∘ isAssignedPosition ⊑ holdsPosition

`isRightSelf` relates each `Right` to itself, so the chain ends only in rights. Without it, the tenant, whose duty is about the
same task as the landlord's right, would be assigned that right too.

| Result | Where |
|---|---|
| Whatever a role with a position classifies holds it, and is a legal subject | `Theorems.classified_holds`, `assigned_*` |
| A company classified by the landlord role can hold the right and not the duty, and a human tenant the duty and not the right | `Independence.right_and_duty_holders` |
| Every position is assigned to some legal function | `Theorems.function_of_*` |
| Social agents have no attitude directly; legal assets are assigned no position | `Theorems.socialAgent_no_attitude`, `asset_no_position` |
| Correlatives: a role has a right towards a task only if some role has a duty towards it, and so on, both ways | `Theorems.right_has_duty`, ... |

The findings on 8.6:

| | Finding | Status in 8.7 |
|---|---|---|
| L1 | Only roles could hold a position, although the domain named social agents | resolved, as above |
| L2 | Will and consciousness evidences became DUL `Object`s | resolved with `isSettingFor`: `Independence.will_not_object` |
| L3 | Every legal norm has a legal text and document, so an unwritten custom is no `LegalNorm` | intended (`Theorems.norm_has_document`); customs are `SocialNorm`s and can be members of `lili:Law`: `Independence.custom_is_social_norm` |
| L4 | The cognitive event in a legal cognitive fact may be that of a person who is not in the fact | intended: `Independence.event_of_someone_else` |
| L5 | A norm that defines a `Status` is not thereby constitutive or a legal definition | resolved with `clo:LegalStatus`: `Theorems.status_norm_is_definition`, `text_has_defined_status`; a social title stays a mere `Status`: `Independence.status_not_legal` |
| L6 | An extenuating circumstance need not be in the setting of a crime; an aggravating one must | resolved, both need a crime: `Theorems.circumstance_has_crime` |
| L7 | Natural and human legal facts can overlap | resolved, declared disjoint: `Theorems.act_not_natural` |
| L8 | A role that nothing plays is an `AgentRole`, so a `LegalAsset` needs a non-agent that plays it | resolved, only agents play an agent role but the converse is dropped: `Theorems.agentRole_players`, `Independence.unplayed_asset`. That assets have no position, and no agent as player, are now axioms (`Theorems.asset_players_not_agents`) |
| L9 | A judgment procedure exists only if some legal case does | resolved, a procedure describes some legal description: `Theorems.case_of_procedure`, `Independence.procedure_without_case` |
| L10 | A legally constructed institution need not be a legal subject | resolved with a subclass axiom |
| L11 | Correlatives were described only in comments | resolved, as above |

**Hohfeld** (`CLO/Hohfeld.lean`, Lean-only). With holder, counterparty and task, the correlatives hold by
definition. The opposites need care: duty is opposed to the privilege of *not* doing the task, and
opposing duty and privilege on the same task would exclude every duty (`same_task_opposites_absurd`).
The ontology's binary properties drop the counterparty. Correlativity survives this projection
(`has_right_duty` and the others), opposition does not (`has_power_and_disability`), so the binary
properties are not declared disjoint (`Independence.power_and_disability`).

HermiT 1.4.5 also finds the three modules with DUL 4.7.1 and d0 consistent, with no unsatisfiable class.

## Epistemic sensing, causation and causality

`../epistemic-causal/EpistemicCausal.ttl` 0.3 over DUL 4.7.1: `EpistemicCausal.TheoryEc E L`, with 31 classes, 51 object properties
(prefix `ec_`) and 240 axioms. `TheoryWithKeysEc` adds DUL's keys and the module's three. `lake build EpistemicCausal` takes about a minute.

| Result | Where |
|---|---|
| Consistent, and every class of DUL and of the module is satisfiable, in one 176-element model | `EpistemicCausal.consistent`, `EpistemicCausal.satisfiable_*` |
| A causation that instantiates a causality has its cause and effect classified by the types of the causality | `Theorems.case_of_causality` |
| Every stance is a belief (about a situation) or an assumption (about a description or concept) | `Theorems.belief_or_assumption` |
| A sensing is an evidenced stance, and its holder conceptualizes its content; whoever relies on an assumption assumes it | `Theorems.sensing_gives_stance`, `relied_on_is_assumed` |
| An association that satisfies an interventional claim must itself be a causality | `Theorems.association_settles_only_as_causality` |
| Truth is irrelevant to a stance: two sensings of the same quality at the same time can be about incompatible attributions; the wrong one is a situation too, and gives the quality no region | `Independence.false_situation` |
| Two agents can interpret the same sensor data differently; a sensor need not be an agent, and can be one | `Independence.same_data_two_interpretations`, `sensor_and_agent` |
| A denial is a meta-belief, a meta-belief is a belief, and a denial is about a belief other than itself | `Theorems.denial_is_metabelief`, `metabelief_is_belief` |
| Neither denying somebody's belief in a situation, nor assuming a theory that the situation satisfies, implies a stance towards the situation | `Independence.denying_and_assuming_are_not_believing` |
| A counterfactual situation is about a causation other than itself; it can have a missed effect, which the cause does not cause | `Theorems.counterfactual_about_causation`, `Independence.missed_effect` |
| Correlated events need not cause each other | `Independence.correlation_is_not_causation` |
| `causes` is not transitive; enabling is not causing; a causality can hold without any case | `Independence.*` |
| Lean-only axiom: no causal cycles between individual events. It is consistent, and excludes backward causation | `Acyclic.lean` |
| Observations do not settle interventions, and interventions do not settle counterfactuals: two pairs of small causal models | `Hierarchy.lean` |

`Hierarchy.lean` does not use DUL. It is the reason for keeping the three kinds of claim apart.

## ArCo Core 2.0

`../arco/` holds a draft alignment of the Core module of [ArCo](https://github.com/ICCD-MiBACT/ArCo), the ontology network of the Italian
cultural heritage catalogue, to DUL 4.7.1 and d0 1.8, with proposed corrections of Core. See [arco/README.md](../arco/README.md) for the findings F1 to F7.

| Module | Suffix, prefix | Classes | Object properties | Axioms |
|---|---|---|---|---|
| `ArCo.OntoPiA` (extract of l0, RO, TI, COV) | `Op`, `l0_` `ro_` `ti_` `cov_` | 20 | 29 | 131 |
| `ArCo.Core` (what both versions share) | `Ac`, `core_` and others | 33, with 10 of other vocabularies | 70 | 274 |
| `ArCo.Published`, `ArCo.Proposed` (what the corrections change) | `Pb`, `Fx` | 0 | 0 | 5, 5 |
| `ArCo.Align` (the alignment) | `Al`, `ad_` | 0 | 1 | 61 |

`ArCo.Published.Aligned` and `ArCo.Proposed.Aligned` join them with DUL and d0; `AlignedWithKeys` adds DUL's keys.

| Result (kernel-checked, only `propext` and `Quot.sound`) | Where |
|---|---|
| Both versions, with DUL (with keys) and d0, are consistent, all 145 classes satisfiable together (164 and 183 elements) | `ArCo.Published.Model`, `ArCo.Proposed.Model` |
| In the published Core the direct higher rank is symmetric, whatever has a category is a category, whatever has a type from a classification system is a classification | `Published.Theorems.F1_*`, `F2_*`, `F3_*` |
| So agents and situations cannot have a category, nor agents and agent roles a type from a system | `F2_no_agent_has_category`, `F3_no_agentRole_typed_by_system`, ... |
| None of these holds in the corrected version | `Proposed.Independence.F1_gone`, `F2_gone`, `F3_gone`, ... |
| Every situation of something is time-indexed (both versions); the last member of an OntoPiA sequence is a sequence (both) | `Core.Theorems.F6_*`, `l0_last_member_is_sequence` |
| With the alignment an agent has the role of its agent roles, whose setting includes the work, the agent, the role and the time | `Align.Theorems.agent_hasRole`, `agentRole_setting` |
| What is classified in time is classified by the concept | `Align.Theorems.classified_in_time` |
| Two authorships with the same painter, role and year stay distinct; they would be one if agent roles were DUL classifications | `Proposed.Independence.two_authorships`, `Proposed.Theorems.agentRole_as_classification_collapses` |

## How the models are checked

`DUL/Kit.lean` represents a class as a bit mask over `Fin n` and a property as an `n × n` bit
matrix, both plain natural numbers. Each axiom shape has a lemma that turns a Boolean check into
the first-order statement. The kernel evaluates these checks with its built-in big-number
arithmetic. Axioms with nested quantifiers use `decide +kernel`, with instances from the kit for
quantifiers over `Fin`.

The models are found by a deterministic chase (`tools/chase.py`). It starts from one seed element
per class. When a new witness is needed, it reuses an existing element if that causes no clash
with disjointness, asymmetry or cardinality; otherwise it creates a fresh element. The search only
proposes a model, and the Lean kernel then checks it independently. As a mutation test, removing a
single edge from a model makes the build fail on exactly the axioms that edge supports.

## Cross-checks

HermiT 1.4.5 (`tools/reasoners/`) finds both DUL 4.7.1 and the merged DUL 4.7.1 +
d0 consistent, with no unsatisfiable classes. Lean proves every subsumption it infers that DUL
does not assert.

HermiT 1.4.5 (OWL API) finds the merge of DUL 4.7.1, d0, the three DOLCE modules and the bridge
consistent.

## Layout

```
DUL/Signature.lean, DUL/Axioms.lean        generated: DUL vocabulary and axioms
DUL/D0/Signature.lean, DUL/D0/Axioms.lean  generated: d0 vocabulary and axioms (extends DUL)
DUL/Model.lean, DUL/D0/Model.lean          generated: finite models, satisfiability theorems
DUL/PreorderModel.lean                     generated: 2-element countermodel
DUL/ExtensionsSat.lean                     generated: satisfiability under the extensions
DUL/Kit.lean                               hand-written: bit-vector model-checking lemmas
DUL/Theorems.lean, DUL/D0/Theorems.lean    hand-written: entailments, d0 polysemy
DUL/Independence.lean, DUL/Extensions.lean hand-written: non-entailments, Lean-only axioms
DUL/QualityRegion.lean                     hand-written: the Quality-Region pattern
models/*.json                              the models found by the chase
axiom_index*.json                          every axiom: Lean name, OWL syntax, Lean statement
DOLCE/{Basic,NaryRel,Epistemic}/          generated: DOLCE vocabulary, axioms, models (Model/ is split in chunks)
DOLCE/Kit.lean, DOLCE/Theorems.lean        hand-written: list-of-rows model-checking lemmas, DOLCE findings
Bridge/Axioms.lean, Bridge/Model/          generated: bridge axioms and the joint model
Bridge/Theorems.lean, Bridge/Frictions.lean, hand-written: bridge entailments, friction points,
  Bridge/Independence.lean                   and their non-entailment
CLO/{Core,Positions,Ili}/, CLO/Model/      generated: CLO vocabulary, axioms, model
CLO/IliData.lean                           generated by tools/gen_clo.py
CLO/Joint, Theorems, Independence, Hohfeld hand-written
ArCo/{OntoPiA,Core,Published,Proposed,Align}/ generated: ArCo vocabulary, axioms, models
ArCo/Joint, Theorems, Independence         hand-written
Framester/                                 generated, except Literal, Projective, TimeIndexed, Theorems, Independence
tools/                                     generators (Python, needs rdflib; HermiT scripts need owlready2 + Java)
tools/owl_ir.py, gen_lean.py, chase2.py,   general OWL pipeline used for the DOLCE modules and the bridge
  gen_model2.py, check.py
tools/reasoners/                           HermiT 1.4.5 / Openllet harness (Maven) and the HermiT 1.3.8 core
```

## Regenerating after editing the OWL files

```sh
cd lean
sh tools/regenerate.sh      # rewrites all generated .lean files and models/*.json
lake build
```

Hand-written proofs refer to axioms by their generated names (see `axiom_index.json`). If an
axiom they use changes, the build reports the stale name, and that proof needs a small edit.
