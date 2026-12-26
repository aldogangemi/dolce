# Framester schema 1.9.3 and its imports

Copies retrieved on 26 December 2026, used as input by `../lean`. `framester.owl` is the file supplied
by Aldo Gangemi; it is triple-for-triple the same graph as the one published at
https://w3id.org/framester/schema/. The `.ttl` files are the Turtle serialisation returned by
https://lode.opencitations.net, to which w3id.org redirects. `skos.rdf` comes from w3.org.

| Import declared by Framester | File | Status |
|---|---|---|
| `cp/owl/descriptionandsituation.owl` | `dns.ttl` (+ `situation`, `classification`, `description`) | found |
| `cp/owl/semiotics.owl` | `semiotics.ttl` | found |
| `cp/owl/specialization.owl` | `special.ttl` | found |
| `cp/owl/coparticipation.owl` | `copart.ttl` (+ `participation`) | found |
| `www.w3.org/2004/02/skos/core` | `skos.rdf` | found |
| `w3id.org/framester/wn/wn30/schema/` | `wn.ttl` | found |
| `w3id.org/framester/framenet/tbox/` | `fn.ttl` | found |
| `ont/own3/own2dul.owl` | `own2dul.ttl` | found |
| `w3id.org/framester/prep/prepont/` | `prep.ttl` | found, but it defines its terms under the old `ont/po/prepont.owl#` IRIs |
| `w3id.org/framester/vn/schema/` | `vn.ttl` | found, but it holds only 2 classes and 2 properties of its own, under the old `vnschema31.owl#` IRIs |
| `w3id.org/framester/pb/schema/` | `pb.ttl` | found, but it is only an ontology header (3 triples, no vocabulary) |
| **`babelnet.org/rdf/`** | | **not found**: the server returns a "Not Found" web page |
| **`ont/metanet/metanetschema.ttl`** | | **not found**: the server returns a web page instead of RDF; Framester uses no MetaNet term |

`cpannotationschema.owl` (annotation properties only) is left out. The schema does not import DUL,
directly or indirectly; it only mentions `dul:sameSettingAs`.

`framester-DUL-alignment.ttl` is not part of Framester. It is a draft that identifies the content
patterns' classes and properties with the DUL 4.5 entities they were cloned from.
