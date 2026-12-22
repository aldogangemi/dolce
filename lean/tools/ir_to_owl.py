"""Serialise an OWLIR axiom list back to RDF/XML (for HermiT runs on subsets of axioms,
e.g. to pinpoint a minimal set of axioms behind an unsatisfiable class)."""
import rdflib
from rdflib import RDF, RDFS, OWL, BNode, URIRef, Literal, XSD
from rdflib.collection import Collection
from owl_ir import NS

INV = {pre: ns for ns, pre in NS.items()}
BASE = "urn:x-autolean:"


def uri(name):
    if name == 'Thing':
        return OWL.Thing
    if name == 'Nothing':
        return OWL.Nothing
    for pre, ns in sorted(INV.items(), key=lambda kv: -len(kv[0])):
        if pre and name.startswith(pre):
            return URIRef(ns + name[len(pre):])
    return URIRef(INV[''] + name)


class Writer:
    def __init__(self, classes=(), oprops=(), dprops=()):
        self.g = rdflib.Graph()
        self.g.add((URIRef(BASE + 'subset'), RDF.type, OWL.Ontology))
        for c in classes: self.g.add((uri(c), RDF.type, OWL.Class))
        for p in oprops: self.g.add((uri(p), RDF.type, OWL.ObjectProperty))
        for p in dprops: self.g.add((uri(p), RDF.type, OWL.DatatypeProperty))

    def lst(self, items):
        b = BNode()
        Collection(self.g, b, items)
        return b

    def pe(self, p):
        if isinstance(p, tuple):
            b = BNode()
            self.g.add((b, OWL.inverseOf, uri(p[1])))
            return b
        return uri(p)

    def ce(self, ce):
        g, k = self.g, ce[0]
        if k == 'name':
            return uri(ce[1])
        b = BNode()
        if k in ('and', 'or'):
            g.add((b, RDF.type, OWL.Class))
            g.add((b, OWL.intersectionOf if k == 'and' else OWL.unionOf, self.lst([self.ce(c) for c in ce[1]])))
            return b
        if k == 'not':
            g.add((b, RDF.type, OWL.Class))
            g.add((b, OWL.complementOf, self.ce(ce[1])))
            return b
        g.add((b, RDF.type, OWL.Restriction))
        g.add((b, OWL.onProperty, self.pe(ce[1] if k in ('some', 'all', 'self') else ce[2])))
        if k == 'some': g.add((b, OWL.someValuesFrom, self.ce(ce[2])))
        elif k == 'all': g.add((b, OWL.allValuesFrom, self.ce(ce[2])))
        elif k == 'self': g.add((b, OWL.hasSelf, Literal(True)))
        else:
            pred = {'min': OWL.minQualifiedCardinality, 'max': OWL.maxQualifiedCardinality,
                    'exact': OWL.qualifiedCardinality}[k]
            g.add((b, pred, Literal(ce[1], datatype=XSD.nonNegativeInteger)))
            g.add((b, OWL.onClass, self.ce(ce[3])))
        return b

    def axiom(self, a):
        g, t = self.g, a[0]
        if t == 'sub': g.add((self.ce(a[1]), RDFS.subClassOf, self.ce(a[2])))
        elif t == 'equiv': g.add((self.ce(a[1]), OWL.equivalentClass, self.ce(a[2])))
        elif t == 'disj':
            b = BNode()
            g.add((b, RDF.type, OWL.AllDisjointClasses))
            g.add((b, OWL.members, self.lst([uri(c) for c in a[1]])))
        elif t in ('dom', 'ddom'): g.add((uri(a[1]), RDFS.domain, self.ce(a[2])))
        elif t == 'rng': g.add((uri(a[1]), RDFS.range, self.ce(a[2])))
        elif t == 'drng': g.add((uri(a[1]), RDFS.range, XSD[a[2]]))
        elif t in ('subprop', 'dsubprop'): g.add((self.pe(a[1]), RDFS.subPropertyOf, self.pe(a[2])))
        elif t == 'inv': g.add((uri(a[1]), OWL.inverseOf, uri(a[2])))
        elif t == 'chain': g.add((uri(a[2]), OWL.propertyChainAxiom, self.lst([self.pe(p) for p in a[1]])))
        elif t == 'key': g.add((uri(a[1]), OWL.hasKey, self.lst([uri(p) for p in a[2]])))
        else:
            ty = {'trans': OWL.TransitiveProperty, 'sym': OWL.SymmetricProperty,
                  'asym': OWL.AsymmetricProperty, 'refl': OWL.ReflexiveProperty,
                  'irrefl': OWL.IrreflexiveProperty, 'func': OWL.FunctionalProperty,
                  'ifunc': OWL.InverseFunctionalProperty, 'dfunc': OWL.FunctionalProperty}[t]
            g.add((uri(a[1]), RDF.type, ty))


def write(path, ir, axioms):
    w = Writer(ir.classes, ir.oprops, ir.dprops)
    for a in axioms:
        w.axiom(a)
    w.g.serialize(path, format='xml')
