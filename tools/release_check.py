"""Checks to run before releasing DUL.owl and d0.owl (needs rdflib):
  - every class and property has an English label and a comment, and every entity label has a language tag;
  - the version IRI agrees with owl:versionInfo;
  - no property that OWL 2 DL requires to be simple is non-simple;
  - the list of non-simple properties in RELEASE_NOTES.md is the computed one.
Usage: python3 tools/release_check.py [--list]      (--list prints the non-simple properties)"""
import os
import re
import sys
from rdflib import Graph, URIRef, BNode, RDF, RDFS, OWL

ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..')
CARD = [OWL.minCardinality, OWL.maxCardinality, OWL.cardinality, OWL.minQualifiedCardinality,
        OWL.maxQualifiedCardinality, OWL.qualifiedCardinality, OWL.hasSelf]
CHARS = [OWL.FunctionalProperty, OWL.InverseFunctionalProperty, OWL.AsymmetricProperty, OWL.IrreflexiveProperty]
name = lambda x: str(x).split('#')[-1]
errors = []


def nonsimple(g):
    """Non-simple object properties (OWL 2 Structural Specification, section 11.1): transitive ones and those
    implied by a chain, closed under inverses, equivalents and super-properties."""
    up = [(a, b) for p in (RDFS.subPropertyOf, OWL.equivalentProperty, OWL.inverseOf) for a, b in g.subject_objects(p)]
    up += [(b, a) for p in (OWL.equivalentProperty, OWL.inverseOf) for a, b in g.subject_objects(p)]
    ns = set(g.subjects(RDF.type, OWL.TransitiveProperty)) | set(g.subjects(OWL.propertyChainAxiom, None))
    while True:
        new = {b for a, b in up if a in ns} - ns
        if not new:
            return {p for p in ns if isinstance(p, URIRef)}
        ns |= new


def need_simple(g):
    ps = {p for t in CHARS for p in g.subjects(RDF.type, t)}
    ps |= {x for so in g.subject_objects(OWL.propertyDisjointWith) for x in so}
    ps |= {p for r, p in g.subject_objects(OWL.onProperty) if any((r, c, None) in g for c in CARD)}
    return ps - set(g.subjects(RDF.type, OWL.DatatypeProperty))


dul, d0 = (Graph().parse(os.path.join(ROOT, f), format='xml') for f in ('DUL.owl', 'd0.owl'))
for f, g in (('DUL.owl', dul), ('d0.owl', d0)):
    ents = {x for t in (OWL.Class, OWL.ObjectProperty, OWL.DatatypeProperty) for x in g.subjects(RDF.type, t)
            if isinstance(x, URIRef) and x != OWL.Thing}
    for x in sorted(ents):
        labels = list(g.objects(x, RDFS.label))
        if not any(l.language == 'en' for l in labels):
            errors.append(f'{f}: {name(x)} has no English label')
        if any(not l.language or re.search(r'\{.*\}', l) for l in labels):
            errors.append(f'{f}: {name(x)} has a label without a proper language tag')
        if not any(True for _ in g.objects(x, RDFS.comment)):
            errors.append(f'{f}: {name(x)} has no comment')
    onto = g.value(None, RDF.type, OWL.Ontology)
    iri = str(g.value(onto, OWL.versionIRI) or 'missing//')
    info = ' '.join(map(str, g.objects(onto, OWL.versionInfo)))
    if iri.split('/')[-2] != max(re.findall(r'(?m)^(?:In )?(\d+(?:\.\d+)+)', info), key=lambda s: [int(i) for i in s.split('.')]):
        errors.append(f'{f}: version IRI {iri} does not match owl:versionInfo')

both = dul + d0
ns = nonsimple(both)
errors += [f'{name(p)} must be simple and is not' for p in need_simple(both) & ns]
computed = sorted(map(name, ns))
if '--list' in sys.argv:
    print('\n'.join(computed))
notes = open(os.path.join(ROOT, 'RELEASE_NOTES.md'), encoding='utf-8').read()
listed = sorted(re.findall(r'^\| `(\w+)`', notes.split('<!-- non-simple -->')[1], re.M))
if listed != computed:
    errors.append(f'RELEASE_NOTES.md: non-simple list differs: {sorted(set(listed) ^ set(computed))}')
print('\n'.join(errors) or 'all release checks passed')
sys.exit(bool(errors))
