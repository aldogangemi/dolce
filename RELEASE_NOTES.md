# Release notes for DUL and DOLCE-Zero

These notes start with DUL 4.7. For earlier versions, see `owl:versionInfo` in the ontology files.

## DUL 4.7.1 (December 2026)

**Change to axioms**

- The range of `conceptualizes` and the domain of `isConceptualizedBy` become `SocialObject ⊔ Situation`. `Situation` left
  `SocialObject` in 4.0, but the comment kept situations among what an agent can conceptualize. Until 4.7, a conceptualized
  situation was inferred to be a `SocialObject`, which is inconsistent if it is also, e.g., an `Event`.

The change only weakens axioms: whatever was consistent with 4.7 still is. An application that relied on inferring `SocialObject`
from `conceptualizes` now gets the union. d0 stays at 1.8, and the non-simple properties are the same.

**Changes to annotations**

- The comments of the two properties say so, and that a conceptualized situation need not be the case. They no longer refer to
  `Conceptualization.owl`, which is not supported anymore.
- `isClassifiedBy`, `classifies` and `hasPart` can be inferred from a situation (`Classification`, `Parthood`). Their comments now warn about
  what such a short form loses: the time, and whether anybody takes the situation as the case.
- The version number in `owl:versionInfo` is a string (it was an `xsd:decimal`), because 4.7.1 is not a decimal.

## DUL 4.7 and d0 1.8 (December 2026)

Revisions that follow a report by the developers of the [SOMA](https://github.com/ease-crc/soma) ontology, who reviewed DUL 4.2.

**Changes to axioms**

- `PhysicalAttribute` and `SocialObjectAttribute` can now be regions for *qualities* of physical and social objects,
  besides the objects themselves. `∀isRegionFor.PhysicalObject` becomes
  `∀isRegionFor.(PhysicalObject ⊔ ∃isQualityOf.PhysicalObject)`, and likewise for social objects. Until 4.6, a quality with a
  `PhysicalAttribute` as region was inferred to be a `PhysicalObject`, which is inconsistent.
- `isPropertPartOf` is renamed `isProperPartOf`. The old IRI stays as a deprecated equivalent property.

Both changes are backward compatible. The first only weakens axioms: whatever was consistent with 4.6 still is. An
application that relied on inferring `PhysicalObject` from `isRegionFor` now gets the union.

**Changes to annotations**

- Every class and property has an English label with a language tag, and a comment.
- `hasInScope`, `includesPart`, `includesWhole`, `SpatioTemporalRegion`, `Quality`, `hasRegion`, `PhysicalAttribute` and
  `SocialObjectAttribute` have clearer comments, with examples.
- DUL and d0 have version IRIs.

**The Quality-Region pattern**

```turtle
:myCup         a dul:PhysicalObject ; dul:hasQuality :colorOfMyCup .
:colorOfMyCup  a dul:Quality        ; dul:hasRegion  :red .
:red           a dul:PhysicalAttribute .      # or a subclass of it, e.g. :ColorRegion
```

When the individual colour of the cup is not relevant, the short form `:myCup dul:hasRegion :red` is enough. The two forms
can be used together.

## Compatibility: non-simple properties

OWL 2 DL does not allow *non-simple* object properties in cardinality and `Self` restrictions, or as functional,
inverse functional, asymmetric, irreflexive or disjoint properties. A property is non-simple when it is transitive or is
implied by a property chain, and so are its inverse and all its super-properties. A new chain can therefore take
an ontology that extends DUL out of OWL 2 DL, even if the chain is about another property.

These are the non-simple properties of DUL 4.7.1 with d0 1.8. All other object properties are simple.

<!-- non-simple -->
| Property | Why | Since |
|---|---|---|
| `associatedWith` | super-property of the others | |
| `classifies` | inverse of `isClassifiedBy` | **4.6** |
| `coparticipatesWith` | chain | |
| `describes` | chains `defines ∘ classifies` and `usesConcept ∘ classifies` | |
| `expresses` | chain | |
| `follows` | transitive | |
| `hasInScope` | chain | |
| `hasPart` | transitive, chain | |
| `hasProperPart` | transitive | |
| `isClassifiedBy` | chain `isEntityIncludedIn ∘ includesConcept` | **4.6** |
| `isDescribedBy` | inverse of `describes` | |
| `isExpressedBy` | inverse of `expresses` | |
| `isInScopeOf` | chain, inverse of `hasInScope` | |
| `isPartOf` | transitive | |
| `isProperPartOf` | transitive | 4.7 (new name) |
| `isPropertPartOf` | equivalent to `isProperPartOf` | |
| `isReferenceOfInformationRealizedBy` | inverse of `realizesInformationAbout` | |
| `isSpecializedBy` | transitive | |
| `precedes` | transitive | |
| `realizesInformationAbout` | chain | |
| `sameSettingAs` | chain | |
| `specializes` | transitive | |
<!-- /non-simple -->

A blank in the last column means that the property was already non-simple in 4.3 or earlier (`isInScopeOf` was added in 4.4).
**Take care when moving to 4.6 or later**: cardinality restrictions on `classifies` or `isClassifiedBy` are no longer in OWL 2 DL.

*If you need a cardinality on one of these properties*, declare a sub-property of it and put the restriction there. The
sub-property stays simple as long as it, its inverse and its sub-properties are not transitive and have no chains. The restriction then counts only the links
stated with the sub-property, not those that a chain infers for `isDescribedBy`, for example.

*The reverse case*: an extension can make a DUL property non-simple, e.g. with a transitive sub-property of `isLocationOf`. This
conflicts with DUL and d0 only for `hasComponent`, `isComponentOf` (asymmetric; `hasComponent` is also in cardinality
restrictions of d0) and `realizesSelfInformation` (`Self`). Since 4.3, `Place` uses `∃isLocationOf.Entity` instead of a
minimum cardinality, so `isLocationOf` is free.

## Versions and downloads

The version IRIs are `http://www.ontologydesignpatterns.org/ont/dul/4.7.1/DUL.owl` and
`http://www.ontologydesignpatterns.org/ont/d0/1.8/d0.owl`. To release a version:

1. Give a new number to any change in the files, annotations included, and add it to these notes.
2. Run `python3 tools/release_check.py`. It checks labels, comments, version numbers and the table above.
3. Publish the file both at the ontology IRI and at the version IRI, and never change the latter afterwards.
4. Tag the commit (`dul-4.7.1`), so that GitHub serves the same files permanently.
