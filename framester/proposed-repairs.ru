# PROPOSED by the AutoLean project, not applied to framester.owl. A SPARQL Update over the Framester
# schema 1.9.4 that removes the causes of findings F1, F2 and F4-F8 (see ../lean/README.md).
# Checked with `python3 tools/check_repairs.py` from ../lean.
PREFIX : <https://w3id.org/framester/schema/>
PREFIX fn: <https://w3id.org/framester/framenet/tbox/>
PREFIX po: <https://w3id.org/framester/prep/prepont/>
PREFIX o2d: <http://www.ontologydesignpatterns.org/ont/own3/own2dul.owl#>
PREFIX ontolex: <http://www.w3.org/ns/lemon/ontolex#>
PREFIX dul: <http://www.ontologydesignpatterns.org/ont/dul/DUL.owl#>
PREFIX rdf: <http://www.w3.org/1999/02/22-rdf-syntax-ns#>
PREFIX rdfs: <http://www.w3.org/2000/01/rdf-schema#>

DELETE DATA {
  # F1 and F7: a selectional type of a role is not a unary projection of a frame
  :unarySelection rdfs:subPropertyOf :unaryProjection .
  # F2: set membership is not a relation to an intensional type
  rdf:type rdfs:subPropertyOf :hasUnaryType .
  # F4: ontolex:reference is functional, so it cannot hold both the DOLCE-Zero and the DUL class
  o2d:d0 rdfs:subPropertyOf ontolex:reference .
  o2d:dul rdfs:subPropertyOf ontolex:reference .
  # F5: the symmetric fn:hasFERelation cannot sit under subsumption (hasSubFE already does)
  fn:hasFERelation rdfs:subPropertyOf :subsumes .
  # F6: frames and lexical units also have semantic types (frame elements keep their own axiom)
  fn:hasSemType rdfs:subPropertyOf :unarySelection .
  # F8: isSenseOf allows one word per sense; synonyms stay under semiotics:isExpressedBy
  po:oprep rdfs:subPropertyOf ontolex:isSenseOf .
} ;

INSERT DATA {
  # The intended reading: a semantic role, punned as an individual, is a DUL role
  :SemanticRole rdfs:subClassOf dul:Role .
}
