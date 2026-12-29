# Framester schema and its imports

`framester.owl` is the Framester schema 1.9.5 by Aldo Gangemi (28 December 2026). Items 1 to 9 are the
changes of 1.9.4 from 1.9.3, items 10 and 11 are new in 1.9.5:

1. It imports DUL 4.6 and DOLCE-Zero and uses DUL's terms directly. The content patterns cloned from DUL
   (`descriptionandsituation`, `coparticipation`, `specialization`, with what they import) are gone:
   `description.owl` makes concepts and descriptions disjoint, which DUL does not. `semiotics.owl` stays;
   the terms it takes from `situation.owl` and `agentrole.owl` are equated to DUL's.
   `specialization.owl#requires`, which does not exist in DUL, is dropped.
2. The property chain of `dul:sameSettingAs` is removed; DUL has it, in the right order.
3. `SemanticRole ⊑ dul:Concept`, and `BinaryProjection` no longer has exactly two `unarySelection`s.
4. Removed: `fn:hasFERelation ⊑ subsumes`, `po:oprep ⊑ ontolex:isSenseOf`, `own2dul:d0 ⊑ ontolex:reference`.
5. `fn:hasSemType ⊑ unarySelection` is replaced by a new property `selectionalSemType`, under both, with
   domain `fn:FrameElement`. FrameNet also gives semantic types to frames and lexical units, where they
   select nothing.
6. `playsRoleIn` is inferred from `dul:isClassifiedBy ∘ semanticRoleOf` instead of `dul:isClassifiedBy ∘ projectionOf`:
   it means that the individual did play the role at some time, a reduction of `dul:Classification`.
7. `prepont.owl#parent`, the IRI the preposition data use, is equivalent to `prep/prepont/parent`.
8. The PropBank import points to the file that holds the vocabulary (see the table).
9. `semiotics.owl#InformationEntity` is equivalent to `dul:InformationEntity`.
10. The classes below it are equivalent too: `dul:InformationObject ≡ sem:Expression`,
    `dul:InformationRealization ≡ sem:Manifestation`. `dul:realizes ⊑ sem:isManifestationOf`, which is more
    general: it also holds when a concrete information is transposed into another, as in a photocopy of a page.
    `dul:InformationObject ⊑ ∃isRealizedBy.InformationRealization`: every information object has a realization,
    not only a manifestation.
11. `dul:expresses skos:closeMatch sem:expresses`: an intensional mapping only. `dul:expresses` reaches any
    social object, so their extensions overlap and neither includes the other.

`metanet.ttl` also differs from the published file: it uses `dul:Concept` and `dul:Description` in place
of the patterns' terms.

To fill `selectionalSemType` from existing data:

```sparql
PREFIX fn: <https://w3id.org/framester/framenet/tbox/>
INSERT { ?fe <https://w3id.org/framester/schema/selectionalSemType> ?t }
WHERE  { ?fe a fn:FrameElement ; fn:hasSemType ?t }
```

The other files were retrieved on 27 December 2026 (Rome time), through https://lode.opencitations.net,
which returns them as Turtle; `skos.rdf` comes from w3.org.

| Import | File | Status |
|---|---|---|
| `cp/owl/semiotics.owl` | `semiotics.ttl` (+ `situation.ttl`) | found |
| `www.w3.org/2004/02/skos/core` | `skos.rdf` | found |
| `w3id.org/framester/framenet/tbox/` | `fn.ttl` | found |
| `w3id.org/framester/wn/wn30/schema/` | `wn.ttl` | found. The published schema now imports `ont/wn/wn30.owl` instead, a different version with no `VerbWordSense` |
| `w3id.org/framester/vn/schema/` | `vn.ttl` | found, now with the full vocabulary |
| `w3id.org/framester/prep/prepont/` | `prep.ttl` | found; terms under the `ont/po/prepont.owl#` IRIs |
| `ont/own3/own2dul.owl` | `own2dul.ttl` | found; its own import `ont/wn/wn30/schema/` is not |
| `ont/pb/pbschema.owl` | `pb.ttl` | found (version 2.2). `w3id.org/framester/pb/schema/` returns only the header of version 2.1 |
| `ont/metanet/metanetschema.ttl` | `metanet.ttl` | found; it imports `w3id.org/framester/schema/1.6`, which is not. `w3id.org/framester/metanet/schema/` returns only a header |
| `ont/dul/DUL.owl`, `ont/d0.owl` | `../DUL.owl`, `../d0.owl` | found, same graphs as the copies in this repository |
| **`babelnet.org/rdf/`** | | **not found** |

`https://w3id.org/framester/schema/` itself does not resolve: it redirects to
`http://137.204.94.218/framester2/http://ontologydesignpatterns.org/ont/framester/framester.owl/`, two
addresses joined together. `cpannotationschema.owl` (annotation properties only) is left out.
