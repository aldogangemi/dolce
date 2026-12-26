# Framester schema and its imports

`framester.owl` is the Framester schema 1.9.3 by Aldo Gangemi with these changes, proposed as 1.9.4:

1. It imports DUL 4.5 and DOLCE-Zero.
2. The property chain of `dul:sameSettingAs` is `hasSetting ∘ isSettingFor`, as in DUL (it was reversed).
   The chain is kept, not dropped, because it is stated on `situation.owl`'s own properties, which DUL's
   chain does not reach unless the two are aligned.
3. `prepont.owl#parent`, the IRI the preposition data use, is equivalent to `prep/prepont/parent`.
4. The PropBank import points to the file that holds the vocabulary (see the table).

`proposed-repairs.ru` holds further changes that are **not** applied. `framester-DUL-alignment.ttl` is a
draft alignment of the content patterns to DUL 4.5. Neither is part of Framester.

The other files were retrieved on 27 December 2026 (Rome time), through https://lode.opencitations.net,
which returns them as Turtle; `skos.rdf` comes from w3.org.

| Import | File | Status |
|---|---|---|
| `cp/owl/descriptionandsituation.owl` | `dns.ttl` (+ `situation`, `classification`, `description`) | found |
| `cp/owl/semiotics.owl`, `cp/owl/specialization.owl` | `semiotics.ttl`, `special.ttl` | found |
| `cp/owl/coparticipation.owl` | `copart.ttl` (+ `participation`) | found |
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
