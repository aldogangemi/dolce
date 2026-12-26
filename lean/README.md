# DUL 4.5, DOLCE-Zero 1.7 and Framester 1.9.4 (proposed) in Lean 4

A Lean 4 translation of `../DUL.owl` (DOLCE+DnS Ultralite 4.5) and `../d0.owl` (DOLCE-Zero 1.7,
as an extension of DUL). It includes kernel-checked finite models, derived theorems,
non-entailments, and two Lean-only mereology axioms.

The project uses Lean 4.33.0 and only Lean's core library, with no Mathlib. A clean `lake build`
takes about 20 minutes, almost all of it spent checking the models. On a machine with 16 GB of
memory or less, build the large models one at a time: `DUL.Model`, `DUL.D0.Model`, then
`Bridge.Model.Defs`, `Bridge.Model.Axioms1` … `Axioms11`, then `lake build`. To build only Framester, run `lake build Framester`.

The same pipeline also translates three DOLCE branch modules (DOLCE-basic, n-ary relations,
epistemic) and a draft DUL–DOLCE alignment; see [DOLCE branches and the bridge](#dolce-branches-and-the-dul-dolce-bridge).
It also translates the [Framester schema](#framester-schema-194-proposed) with its lexical vocabularies.

## What is translated

| | DUL 4.5 | d0 1.7 |
|---|---|---|
| Classes | 82 | 10 (prefixed `d0_`) |
| Object properties | 123 | 2 |
| Data properties | 5 | 0 |
| Logical axioms | 664 | 23 |

The translation uses the standard first-order reading of OWL 2 Direct Semantics. Each axiom is
one named field, and its docstring gives the axiom in OWL functional syntax. Labels and comments
are kept as docstrings on the vocabulary. The theories are typeclasses, not global `axiom`s:

```lean
class DUL.Theory (E : Type u) (L : outParam (Type v)) extends Taxonomy E L, Definitions E L, ...
class DUL.D0.TheoryD0 (E : Type u) (L : outParam (Type v)) extends DUL.Theory E L, TaxonomyD0 E L, ...
```

So every theorem is proved for an arbitrary model, and Lean's own logic gains no axioms.

**HasKey.** In OWL, `HasKey` applies only to named individuals. That covers DUL 4.5's five
3-place keys, on `Parthood`, `BeingAt` and the three Attribution classes. Lean has no notion of "named", so its first-order
reading applies to all elements and is strictly stronger. These keys are therefore kept apart, in
`TheoryWithKeys` and `TheoryWithKeysD0`. All models below satisfy the keyed theories, so every
positive result also holds for the weaker OWL reading.

**DUL 4.5 (Dec 2026).** `../DUL.owl` now includes the Attribution pattern (`Attribution`,
`IndividualAttribution`, `DimensionalAttribution`, `includesAttribute`), keyed on
`includesEntity includesAttribute includesTime`. The projection properties (`includesTime`,
`includesAttribute`, `includesEvent`, `includesObject`, `includesPlace`, `includesPart`, ...) now sit
directly under `isSettingFor` rather than under `includesEntity`, which removes the key collapse
found in the earlier draft (see `Bridge.Independence.F6_resolved`). `includesPart` and
`includesWhole` gain inverses, and `isAttributeIncludedIn` is new.

## Results (all kernel-checked)

| Result | Where |
|---|---|
| DUL 4.5 is consistent, and all 82 classes are satisfiable together in one 85-element model | `DUL.consistent`, `DUL.satisfiable_*`, `DUL/Model.lean` |
| DUL 4.5 + d0 is consistent, and all 92 classes are satisfiable together in one 103-element model | `DUL.D0.consistent`, `DUL.D0.satisfiable_*`, `DUL/D0/Model.lean` |
| HermiT-inferred subsumptions not asserted in DUL: `Entity ≡ Thing`, `Transition ⊑ TimeIndexedRelation` (now via `includesTime ⊑ includesEntity ⊑ isSettingFor`), `WorkflowExecution ⊑ PlanExecution`, `ObjectAggregate ⊑ Object` | `DUL/Theorems.lean` |
| Other DUL entailments: objects never overlap regions, every agent participates in an event, and more | `DUL/Theorems.lean` |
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
| DUL + d0 + the three DOLCE modules + the bridge (1241 axioms) is consistent, all 164 classes satisfiable together (325 elements, including a two-roses scenario: two qualities with the same region at the same time) | `Bridge.consistent`, `Bridge.satisfiable_*` |
| Bridge entailments: DOLCE reified participation gives DUL participation; every concept that `de:constantClassification`-classifies something is a DUL `Role`; reified relationships satisfy a DUL `Description` and are never `Object`s; `dn:ReifiedTemporalisedRelationship ⊑ TimeIndexedRelation` | `Bridge/Theorems.lean` |
| Frictions: each of five tempting mappings (`isPartOf ⊑ db:partOf`, `db:temporallyLocatedAt ⊑ hasTimeInterval`, `de:Content ⊑ Description`, `SocialAgent ⊑ db:SocialAgent`, `Situation ⊑ dn:ReifiedRelationship`) empties a class or excludes situations from DOLCE particulars; none of the five is entailed by the bridge | `Bridge/Frictions.lean`, `Bridge/Independence.lean` |
| Attribution (DUL Dec 2026): `DimensionalAttribution` hosts DOLCE's time-indexed qualia (`dn:RRelTempQuale`); `de:Content ⊑ Abstract` and `db:temporallyLocatedAt ⊑ isObservableAt` are entailed | `Bridge/Theorems.lean` (T6–T8) |
| DUL 4.5 keys give DOLCE an identity criterion for time-indexed qualia: same quality, region and time imply the same `dn:RRelTempQuale` | `Bridge.Theorems.T9_quale_identity` |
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

## Framester schema 1.9.4 (proposed)

`../framester/` holds the schema 1.9.3 with three changes agreed with its author (see its README) and
all its imports except `babelnet.org/rdf/`, which cannot be downloaded. `Framester.Core.TheoryFs E` is
the import closure without DUL and d0, and `Framester.Aligned.TheoryFa E` adds those two and a draft
alignment:

| Module | Suffix, prefixes | Classes | Object / data properties | Axioms |
|---|---|---|---|---|
| `Framester.Patterns` (situation, classification, description, D&S, participation, coparticipation, specialization, semiotics) | `Cp`: `sit_ cla_ des_ das_ par_ cop_ spe_ sem_ agr_` | 13 | 30 / 0 | 117 |
| `Framester.Skos` | `Sk`: `skos_` | 5 | 17 / 1 | 42 |
| `Framester.WordNet` | `Wn`: `wn_` | 15 | 41 / 8 | 188 |
| `Framester.FrameNet` | `Fn`: `fn_` | 17 | 69 / 49 | 497 |
| `Framester.Lexica` (VerbNet, Preposition Project, OntoWordNet-to-DUL, PropBank, MetaNet) | `Lx`: `vn_ poOld_ o2d_ pb_ mn_` | 45 | 65 / 11 | 189 |
| `Framester.Core` (the schema itself, with OntoLex, Lemon and BabelNet terms) | `Fs`: `fs_ ontolex_ lemon_ bn_ trope_ po_` | 46 | 54 / 0 | 407 |
| Total (terms shared by two modules counted once) | | 136 | 274 / 69 | 1440 |

`...Old_` marks ontologydesignpatterns.org IRIs that the schema equates with its w3id.org ones.
Data values live in `Framester.Literal`, where the datatypes are definitions with disjoint value
spaces. `subPropertyOf owl:topObjectProperty` axioms say nothing and are skipped.
`rdf:type` and `owl:Class`, which the schema uses as an ordinary property and class, become the
ordinary predicates `rdf_type` and `owl_Class`; this use is outside OWL 2 DL. The 415 preposition
types and topics are data over the theory (`Framester.PrepData.TheoryPrep`); the PropBank and MetaNet
individuals are not translated.

The draft `../framester/framester-DUL-alignment.ttl` equates the content patterns' terms with the DUL
terms they were cloned from (4 classes, 14 properties) and places the participation patterns under DUL
(2 classes, 3 properties). Without it, importing DUL adds nothing to the patterns: they have their own
IRIs, so for instance `situation:isSettingFor` is unrelated to `dul:isSettingFor`.

| Result (kernel-checked, only `propext` and `Quot.sound`) | Where |
|---|---|
| The schema with its imports is consistent, all 136 classes satisfiable together (167 elements), including a Commerce_buy-style scenario | `Framester.Core.consistent`, `satisfiable_*`, `Independence.scenario_consistent` |
| It stays consistent with the 415 preposition individuals (names may co-denote, as in OWL) | `Framester.PrepData.consistent` |
| Framester + DUL 4.5 with keys + d0 + draft alignment is consistent, all 228 classes satisfiable together (255 elements) | `Framester.Aligned.consistent`, `satisfiable_*` |
| **F1** Every `SemanticRole` is a `Description`, so none is a `Concept` (`unarySelection ⊑ unaryProjection ⊑ usesConcept`) | `F1_role_not_concept` |
| **F2** Nothing can have a `Frame` as its `rdf:type` (`rdf:type ⊑ hasUnaryType`, range `UnaryProjection ⊑ Concept`) | `F2_no_instance_of_frame` |
| **F3**, corrected in 1.9.4: `dul:sameSettingAs` relates the entities in one situation, and no longer the situations that share an entity | `F3_entities_sharing_situation`, `F3_situations_not_entailed` |
| **F4** A synset's `own2dul:d0` and `own2dul:dul` classes must be identical (both under the functional `ontolex:reference`) | `F4_d0_eq_dul` |
| **F5** FrameNet's `excludes`, `requires` and `hasSubFE` make the two frame elements subsume each other | `F5_excludes_mutual`, `F5_subFE_mutual` |
| **F6** Frames and lexical units with a semantic type become binary projections, with at most two semantic types | `F6_semType_binaryProjection`, `F6_at_most_two_semTypes` |
| **F7** A role whose selectional type classifies anything becomes a `Frame` | `F7_role_becomes_frame` |
| **F8** Two words attached to one preposition sense by `oprep` are the same word | `F8_one_preposition` |
| **F9**, corrected in 1.9.4: the preposition data's `parent` links are subsumptions | `F9_parent_subsumed` |
| With the alignment: no semantic role is a DUL `Role` (from F1); two participants of an event co-participate, and an event with one participant is possible | `Framester/AlignedTheorems.lean` |

HermiT 1.4.5 also finds the closure, and its plain merge with DUL 4.5 and d0, consistent with no
unsatisfiable class.

`../framester/proposed-repairs.ru` is a SPARQL Update, not applied to the schema, that removes the
causes of F1, F2 and F4–F8: it deletes seven sub-property axioms and adds `SemanticRole ⊑ dul:Role`.
`tools/check_repairs.py` states each intended situation as facts. HermiT rejects them with the current
schema and accepts them with the repaired one, separately and all together with DUL, d0 and the
alignment; four entailments that must survive do. This part is checked by HermiT, not in Lean.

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

HermiT, run through owlready2 (`tools/hermit_*.py`), finds both DUL 4.4 and the merged DUL 4.4 +
d0 consistent, with no unsatisfiable classes. Lean proves every subsumption it infers that DUL
does not assert.

HermiT 1.4.5 (OWL API) finds the merge of DUL 4.5, d0, the three DOLCE modules and the bridge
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
models/*.json                              the models found by the chase
axiom_index*.json                          every axiom: Lean name, OWL syntax, Lean statement
DOLCE/{Basic,NaryRel,Epistemic}/          generated: DOLCE vocabulary, axioms, models (Model/ is split in chunks)
DOLCE/Kit.lean, DOLCE/Theorems.lean        hand-written: list-of-rows model-checking lemmas, DOLCE findings
Bridge/Axioms.lean, Bridge/Model/          generated: bridge axioms and the joint model
Bridge/Theorems.lean, Bridge/Frictions.lean, hand-written: bridge entailments, friction points,
  Bridge/Independence.lean                   and their non-entailment
Framester/                                 generated, except Literal, Theorems, Independence, AlignedTheorems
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
