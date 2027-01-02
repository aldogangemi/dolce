"""Extract from OntoPiA the part that ArCo Core builds on: all of l0 and RO, the object-level part of TI
(temporal entities), and COV:Organization. Axioms on data properties of TI are left out.
Usage: python3 -I tools/arco_imports.py DIR_WITH_RDF_FILES OUT.ttl"""
import sys
import rdflib
from rdflib import BNode, OWL, RDF, RDFS, URIRef

src, out = sys.argv[1:]
I = 'https://w3id.org/italia/onto/'
G = {m: rdflib.Graph().parse(f'{src}/{m}.rdf', format='xml') for m in ('l0', 'RO', 'TI', 'COV')}
TI = ['TemporalEntity', 'TimeInterval', 'TimeInstant', 'TimeIndexedEvent', 'hasTemporalEntity', 'isTemporalEntityOf', 'atTime',
      'hasTimeParameter', 'fallsInside', 'hasTimeInstantInside', 'hasTemporalCoverage']
LOGIC = {RDFS.subClassOf, RDFS.subPropertyOf, RDFS.domain, RDFS.range, OWL.inverseOf, OWL.disjointWith, OWL.equivalentClass,
         OWL.equivalentProperty, RDFS.label, RDFS.comment}
KINDS = {OWL.Class, OWL.ObjectProperty, OWL.DatatypeProperty, OWL.FunctionalProperty, OWL.TransitiveProperty}
dprops = {s for g in G.values() for s in g.subjects(RDF.type, OWL.DatatypeProperty)}
res = rdflib.Graph()
for p, n in (('l0', I + 'l0/'), ('ro', I + 'RO/'), ('ti', I + 'TI/'), ('cov', I + 'COV/'), ('owl', str(OWL))):
    res.bind(p, n)


def copy(g, b):
    for p, o in g.predicate_objects(b):
        res.add((b, p, o))
        if isinstance(o, BNode):
            copy(g, o)


def take(m, s, only_named=False):
    g = G[m]
    for t in g.objects(s, RDF.type):
        if t in KINDS:
            res.add((s, RDF.type, t))
    for p, o in g.predicate_objects(s):
        if p not in LOGIC:
            continue
        if isinstance(o, BNode):
            if only_named or (m == 'TI' and g.value(o, OWL.onProperty) in dprops):
                continue
            copy(g, o)
        res.add((s, p, o))


for m in ('l0', 'RO'):
    for s in {s for t in KINDS for s in G[m].subjects(RDF.type, t) if str(s).startswith(f'{I}{m}/')}:
        take(m, s)
for s, o in G['RO'].subject_objects(RDFS.subClassOf):      # RO also restricts l0:Agent
    if str(s).startswith(I + 'l0/'):
        take('RO', s)
for x in TI:
    take('TI', URIRef(f'{I}TI/{x}'))
take('COV', URIRef(I + 'COV/Organization'), only_named=True)
onto = URIRef('https://w3id.org/italia/onto/extract-for-arco-core')
res.add((onto, RDF.type, OWL.Ontology))
res.add((onto, RDFS.comment, rdflib.Literal('Extract of OntoPiA (github.com/italia/dati-semantic-assets, CC-BY 4.0): l0 0.8, RO 0.3, '
        'and the terms of TI 0.8 and COV 0.12 that ArCo Core uses. Made by lean/tools/arco_imports.py.', lang='en')))
res.serialize(out, format='turtle')
print(len(res), 'triples')
