# DOLCE branches (copies)

Verbatim copies of three OWL modules of the DOLCE branch that starts from the original DOLCE
terms (Endurant, Perdurant, Quality, Abstract, ...), maintained at
[appliedontolab/DOLCE](https://github.com/appliedontolab/DOLCE), folder `OWL/`, branch `main`.
They were fetched on 2026-12-21 from `raw.githubusercontent.com`. The upstream commit could not
be recorded (the GitHub API for that repository was not reachable from the build machine), so the
SHA-256 sums identify the copies.

| File | Ontology IRI | Version IRI | SHA-256 |
|---|---|---|---|
| `DOLCEbasic.owl` | `https://w3id.org/DOLCE/OWL/DOLCEbasic` | `.../DOLCEbasic/3.5` | `589fb790…6d041` |
| `DOLCEnaryRel.owl` | `https://w3id.org/DOLCE/OWL/DOLCEnaryRel` | `.../DOLCEnaryRel/4.5` | `4e85782f…9b99d` |
| `DOLCEepistemic.owl` | `https://w3id.org/DOLCE/OWL/DOLCEepistemic` | (none; imports `DOLCEnaryRel/4.5`) | `1ee247f4…dc91c1` |

`DOLCEnaryRel` imports `DOLCEbasic`, and `DOLCEepistemic` imports `DOLCEnaryRel`. The files are
licensed CC-BY 4.0 by their authors (see the ontology annotations). They are kept here unchanged
so that the Lean translation in `../lean/DOLCE/` and the alignment in `../DUL-DOLCE-bridge.ttl`
can be regenerated and checked against a fixed source.
