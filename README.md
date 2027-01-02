# dolce
A new repository to manage DOLCE+DnS-UltraLite (DUL), DOLCE-Zero (d0) updates, and some of their extensions.

It now contains alignments (see DUL-DOLCE-bridge.ttl) between DUL/d0 and three DOLCE modules from LOA (https://github.com/appliedontolab/DOLCE): DOLCEbasic, DOLCEepistemic, and DOLCEnaryRel.

Besides terminological differences (DUL uses intuitive terms), DUL+DnS \delta domain of interpretation not only covers the same domain as the three LOA's DOLCE modules, but also extends its signature and \delta to more specific classes and properties that have been used in the last 20 years to provide a foundational grounding to lexical resources (WordNet, FrameNet, PropBank, etc.), and to core domain ontologies, e.g., CLO, the Core Legal Ontology (https://github.com/aldogangemi/corelegalontology), ECMO, the Extended Crisis Management Ontology (https://github.com/aldogangemi/ecmo), etc. 
In particular, the n-ary and epistemic/social perspectives are designed by means of the D&S (Descriptions and Situations) design pattern framework, which enables a constructivist dual first-order \delta for both intensional and extensional interpretation of predicates, exploiting OWL2 'punning'. 
The D&S design pattern constitutes the main difference from LOA's DOLCE modules, which commit to the Observation (a social object) vs. Content (an abstract) epistemic perspective, but not to the dual Situation (a constructive setting that covers also the cognitive entity underlying reified n-ary relations) vs. Description (a relational object) neuro-cognitive perspective, which cannot be aligned without generating inconsistencies.
The D&S pattern has been used as a formal semantics for Fillmore's Frame Semantics, as implemented in the Framester schema.

All modules (including LOA's DOLCE ones) have been translated to Lean and machine checked.

## Releases

The current versions are DUL 4.7.1 and d0 1.8. [RELEASE_NOTES.md](RELEASE_NOTES.md) lists the changes and the non-simple properties,
which matter to ontologies that extend DUL and need to stay in OWL 2 DL. Run `python3 tools/release_check.py` before a release.

## Lean 4 translation and verification

`lean/` contains a Lean 4 translation of DUL and d0 with machine-checked consistency, class
satisfiability, derived theorems and Lean-only mereology axioms. See [lean/README.md](lean/README.md).

`framester/` holds the Framester schema (1.9.5) with its imports. It is
aligned directly to DUL and d0. Its Lean translation is in lean/Framester/.

`epistemic-causal/` holds a draft extension module of DUL for epistemic stances and sensing, causation, and causality with Pearl's
causal models. See [epistemic-causal/README.md](epistemic-causal/README.md). Its Lean translation is in lean/EpistemicCausal/.

`clo/` holds copies of the Core Legal Ontology (8.7) and its two extensions, normative positions and legal ILI.
Their Lean translation is in lean/CLO/.

`arco/` holds a draft alignment of ArCo Core 2.0 (the ontology network of the Italian cultural heritage catalogue) to DUL and d0, with
proposed corrections of Core and checks on its data. See [arco/README.md](arco/README.md). Its Lean translation is in lean/ArCo/.
