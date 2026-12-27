"""Merge the Framester closure into one RDF/XML file for DL reasoners (HermiT 1.4.5, Openllet).
rdf:type and owl:Class, which Framester uses as an ordinary property and class (OWL Full), are renamed
to proxies; owl:topObjectProperty axioms (no content) and the preposition individuals are dropped.
Usage: python3 tools/merge_framester.py OUT.owl IN1 [IN2 ...]"""
import sys
import rdflib
from rdflib import OWL, RDF, RDFS, URIRef
FS = 'https://w3id.org/framester/schema/'
REN = {RDF.type: URIRef(FS + 'rdf_type_proxy'), OWL.Class: URIRef(FS + 'owl_Class_proxy'),
       RDF.List: URIRef(FS + 'rdf_List_proxy')}
g = rdflib.Graph()
for p in sys.argv[2:]:
    g.parse(p, format='turtle' if p.endswith('.ttl') else 'xml')
annot = set(g.subjects(RDF.type, OWL.AnnotationProperty))
out = rdflib.Graph()
inds = set(g.subjects(RDF.type, OWL.NamedIndividual))
ontos = set(g.subjects(RDF.type, OWL.Ontology))
for s, p, o in g:
    if s in inds or s in ontos or s in annot or p in annot or o == OWL.topObjectProperty \
            or p in (RDFS.comment, RDFS.label, RDFS.isDefinedBy, RDFS.seeAlso) or str(p).startswith('http://purl.org/dc'):
        continue
    s = REN.get(s, s)
    if p != RDF.type:
        o = REN.get(o, o)
    out.add((s, p, o))
for old, new in REN.items():
    out.add((new, RDF.type, OWL.ObjectProperty if old == RDF.type else OWL.Class))
sub = rdflib.Graph(); sub += out
for c in set(out.objects(None, RDFS.subClassOf)) | set(out.subjects(RDFS.subClassOf, None)) | set(out.subjects(OWL.equivalentClass)) \
        | set(out.objects(None, RDFS.domain)) | set(out.objects(None, OWL.someValuesFrom)):
    if isinstance(c, URIRef) and not str(c).startswith('http://www.w3.org/2001/XMLSchema') and c != OWL.Thing \
            and not str(c).startswith(str(RDFS)):
        out.add((c, RDF.type, OWL.Class))
dps = set(out.subjects(RDF.type, OWL.DatatypeProperty))
for p in set(out.subjects(RDFS.subPropertyOf)) | set(out.objects(None, RDFS.subPropertyOf)) \
        | set(out.subjects(OWL.equivalentProperty)) | set(out.objects(None, OWL.equivalentProperty)):
    if isinstance(p, URIRef) and p not in dps:
        out.add((p, RDF.type, OWL.ObjectProperty))
out.add((URIRef('urn:merged'), RDF.type, OWL.Ontology))
out.serialize(sys.argv[1], format='xml')
print(len(out), 'triples')
