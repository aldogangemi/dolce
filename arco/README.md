# ArCo Core, aligned to DUL 4.7.1 and d0 1.8

[ArCo](https://github.com/ICCD-MiBACT/ArCo) is the ontology network of the Italian cultural heritage catalogue (ICCD). This folder
holds a **draft** alignment of its Core module to DUL and DOLCE-Zero, a corrected copy of Core, and the results of checking
both. Everything here was read from ArCo's `master` at commit `275ab97` (11 November 2026). Nothing has been sent to ArCo.

| File | Content |
|---|---|
| `arco-core-dul.ttl` | the new alignment (draft 0.1): 61 axioms |
| `core-fixes.patch`, `core-fixed.owl` | the proposed corrections of Core, as a patch for ArCo's `ArCo-release/ontologie/core/core.owl` and applied |
| `sources/core.owl`, `sources/core-aligns.owl` | unchanged copies of Core 2.0 and its current alignments (CC-BY 4.0) |
| `sources/ontopia-extract.ttl` | the part of OntoPiA (l0, RO, TI, COV) that Core builds on, made by `../lean/tools/arco_imports.py` (CC-BY 4.0) |
| `tools/check_data.py` | checks instance data against a set of ontologies |
| `../lean/ArCo/` | the Lean translation: [lean/README.md](../lean/README.md#arco-core-20) |

## 1. The modules

The top-level files (`ontologie/<module>/<module>.owl`, which w3id serves) are newer than the numbered folders for several modules.
Classes are counted by what they reach through named superclasses.

| Module | Version | Classes | under Core | only under OntoPiA | under neither |
|---|---|---|---|---|---|
| core | 2.0 | 23 | | | |
| arco | 2.0 | 46 | 17 | 27 | 2 |
| catalogue | 2.0 | 52 | 2 | 50 | 0 |
| context-description | 2.0 | 176 | 90 | 71 | 15 |
| cultural-event | 2.0 | 15 | 8 | 6 | 1 |
| denotative-description | 2.0 | 51 | 27 | 24 | 0 |
| location | 2.0 | 75 | 40 | 35 | 0 |
| construction-description | 1.0 | 82 | 25 | 56 | 1 |
| natural-specimen-description | 1.0 | 139 | 68 | 69 | 2 |
| musical-instrument | 1.0 | 5 | 2 | 3 | 0 |
| clothing-description | 0.1 (version IRI) | 20 | 6 | 14 | 0 |
| archive | 0.2 (content; there is a 1.0 folder) | 5 | 2 | 1 | 2 |
| cataloguing-campaign | 0.1 | 11 | 6 | 3 | 2 |
| arco-lite | 1.0 | 2 | 0 | 0 | 2 |

So the modules use Core, but about half of the classes bypass it and go to OntoPiA's `l0` directly, and only a minority of object
properties specialise a Core property (124 of 321 in context-description, 57 of 155 in denotative-description, 32 of 104 in location).
Problems in the links between modules:

- `clothing-description` imports context-description and denotative-description 1.3, not 2.0; `cataloguing-campaign` uses Core without importing it.
- References to Core terms that no longer exist: `core:Event` (cultural-event), `core:TimeIndexedSituation` (denotative-description, location,
  natural-specimen-description), `core:TimeIndexedEvent` (natural-specimen-description), and the typo `core:isAgentinvolvedIn` (context-description).
- `context-description-aligns` uses `d0:Topic`, which d0 1.8 no longer has (`d0:Subject` replaces it). The other DUL terms in the modules' alignments exist.
- Core uses RO, TI and COV without importing them, imports CLV without using it, and refers to terms of natural-specimen-description, a module above it.

Classes that no individual can belong to, with or without DUL (HermiT 1.4.5, each module with Core):

| Class | Why | Possible repair |
|---|---|---|
| `context-description:AudioDocumentation` | a format that is both a `DocumentationType` (a concept) and a `Format` (a description) | union instead of intersection |
| `catalogue:InformationForm` (deprecated) | a `CatalogueRecord`, in an `AllDisjointClasses` with it | take it out of the disjointness |
| `construction-description:Roof` | every type is a `RoofType`, as a horizontal element it has a `HorizontalElementType`, and the two are disjoint | `RoofType ⊑ HorizontalElementType`, without the disjointness |
| `arco:CartographicTheme`, `CartographicSymbol`, `CartographicClassification` | `CartographicTheme ⊑ ∃isCartographicThemeOf.CartographicTheme` | the filler should be `CartographicClassification` |
| `arco:ThematicCategory` | F2 below and the previous one | both repairs (then all four are satisfiable) |

With the new alignment no further class becomes empty in cultural-event, location, denotative-description, context-description, construction-description, clothing-description,
musical-instrument, arco, archive and cataloguing-campaign. For catalogue with the alignment neither HermiT nor Openllet finished in the
time given; natural-specimen-description was checked without the alignment only; all modules together were not decided.

## 2. The current alignment (`core-aligns.owl`)

Only `core:Situation` is aligned among the classes, and about 15 properties. Of the 23 Core classes, 2 get a DUL superclass other than
`Entity`. It is consistent with DUL 4.7.1, but with it

- an `AgentRole` is inferred to be a `dul:Role`, and a `dul:Object`;
- every place of DUL is a `core:Location` (from an equivalence of the two `hasLocation`);
- a classification is classified by the concept it uses, instead of the thing classified;
- the agent of an agent role is not linked to the role, and the work is not in the setting.

## 3. The new alignment

Every axiom goes from ArCo or OntoPiA to DUL or d0, and the only equivalence is `l0:Entity ≡ dul:Entity`, so the alignment says
nothing new about DUL. It gives 22 of the 23 Core classes a DUL or d0 superclass below `Entity` (all but `core:Entity`; `EventOrSituation` gets a union, event or situation).

| ArCo | DUL / d0 | Reason |
|---|---|---|
| `EventOrSituationInTime` | ⊑ `TimeIndexedRelation` | it has a time and participants in its setting; it may also be a `dul:Event` |
| `hasTemporalEntity` of such a situation | `includesTime`, by a chain | `hasTemporalEntity` is also used for objects, so the chain starts from a helper property that holds only for situations |
| `hasAgent`, `hasRole` of an `AgentRole` | `includesAgent`, `isSettingFor`; the agent `hasRole` the role, by a chain | D&S reading of a time-indexed role |
| `hasClassificationInTime` ∘ `hasConcept` | ⊑ `isClassifiedBy` | the thing is classified, not the classification |
| `hasConcept` | ⊑ `associatedWith` only | it goes both from things and from classifications |
| `hasType`, `hasCategory`, `isClassifiedBy` | ⊑ `isClassifiedBy` | |
| `ClassificationSystem`, `definesConcept`, `hasClassificationSystem` | `Description`, `defines`, `satisfies` | a thesaurus is a description that defines concepts |
| `hasHigherRank` | ⊑ `specializes` | |

Rejected alternatives:

- **`AgentRole ⊑ dul:Classification`.** DUL's key for classifications (entity, concept, time) would identify two authorships of the same
  painter in the same year. Lean proves the collapse (`agentRole_as_classification_collapses`) and has a model of the chosen alignment with two distinct ones.
- **Equivalences of `Situation`, `hasPart`, `hasLocation`**, as in the current file: they put all of DUL's situations and places in ArCo.
- **`core:describes ⊑ dul:describes`.** DUL's relation goes from a description to an entity as seen by it; Core's is used for any description in a record.

Open point: in Core, `hasConstituent` is also a part-of relation, which DUL keeps apart. An `Identifier` is a `Characteristic`, so an identifier
that is also an information object would have to be a d0 parameter.

## 4. Findings in the published Core

F1 to F4 and F6 are theorems in `../lean/ArCo/Theorems.lean`. They follow from ArCo and OntoPiA alone, without DUL.

| | Finding | Consequence | Patch |
|---|---|---|---|
| F1 | `hasDirectHigherRank` is the inverse of itself | if the genus is above the species, the species is above the genus | inverse is `hasDirectLowerRank` |
| F2 | domain and range of `isCategoryOf` are exchanged | whatever has a category is a category; an agent or situation with a category is inconsistent | exchanged back |
| F3 | chain `hasConcept ∘ isDefinedByClassificationSystem ⊑ hasClassificationSystem` | whatever has a type from a thesaurus is a `Classification`; an agent or an agent role with such a type is inconsistent | chain dropped |
| F4 | `Classification ⊑ l0:Object`, while `ClassificationInTime` is a situation | each classification in time is both | `⊑ core:Situation` |
| F5 | `core:Agent` is not under `l0:Agent` | the disjointness of agents and situations does not reach it | `⊑ l0:Agent` |
| F6 | `hasSituation ⊑ hasEventOrSituationInTime` | every situation of something has a time, so the distinction is lost | not patched: a design decision |
| F7 | missing imports (section 1) | a tool that loads Core alone lacks most of its axioms | RO, TI, COV added |

In OntoPiA's `l0`, domain and range of `hasLastMember` are exchanged, so the last member of a sequence is a sequence, without end.

## 5. Checks on data

ArCo's repository has no knowledge graph: it has toy data for the tests and 43 converted catalogue records (17,276 triples). The
knowledge graph is distributed from `arco.istc.cnr.it`, and is not used here yet.

`tools/check_data.py` closes each record under a sound but incomplete subset of OWL 2 RL, with all modules loaded. Each clash it reports is a
real inconsistency; no clash is not a proof of consistency.

| Core | Alignment | Inconsistent records | Individuals inferred to be a `core:Category` |
|---|---|---|---|
| published | none, current or new | 3 of 43 | 269 |
| corrected | none or new | 0 of 43 | 96 |

The difference, 173 individuals in the 43 records, is F2: cultural properties with a cataloguing category become categories. In the three inconsistent
records something with a category also has an inventory or an archive, whose domain in context-description is a situation. F3 does not show in these records, which do not state the
classification system of a type. They are partly of older versions: 51 of the terms they use are not declared in the current modules. The 131 toy
files that parse have no clash in any version (12 do not parse).

## 6. Reproducing

```sh
python3 -I arco/tools/check_data.py -o NAME=ontology1,ontology2,... record1.ttl record2.ttl ...
cd lean && sh tools/regenerate.sh && lake build ArCo
```
