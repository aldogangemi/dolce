"""Parse DUL.owl (RDF/XML) into a small intermediate representation (IR).

Class expressions (ce):
  ('name', C) | ('and', [ce]) | ('or', [ce]) | ('some', P, ce) | ('all', P, ce)
  | ('self', P) | ('card', n, P) | ('minq', n, P, ce)
Property expressions: a name P, or ('inv', P) inside chains.
"""
import rdflib
from rdflib import RDF, RDFS, OWL, BNode, Literal
from rdflib.collection import Collection

DUL = "http://www.ontologydesignpatterns.org/ont/dul/DUL.owl#"
D0 = "http://www.ontologydesignpatterns.org/ont/d0.owl#"   # d0 names get the prefix d0_
PREFIX = {DUL: '', D0: 'd0_'}


def local(u):
    s = str(u)
    for ns, pre in PREFIX.items():
        if s.startswith(ns):
            return pre + s[len(ns):]
    return s.split('#')[-1]


def owned(u):
    """Entities a file declares in one of the known namespaces."""
    return not isinstance(u, BNode) and any(str(u).startswith(ns) for ns in PREFIX)


class IR:
    def __init__(self, path):
        g = rdflib.Graph()
        for p in path.split(','):
            g.parse(p, format='xml')
        self.g = g
        self.classes = sorted(local(c) for c in g.subjects(RDF.type, OWL.Class) if owned(c))
        self.oprops = sorted(local(p) for p in g.subjects(RDF.type, OWL.ObjectProperty) if owned(p))
        self.dprops = sorted(local(p) for p in g.subjects(RDF.type, OWL.DatatypeProperty) if owned(p))
        self.datatypes = sorted(local(d) for d in g.subjects(RDF.type, RDFS.Datatype))
        # Properties used in a HasKey without any declaration (DUL 4.4 + Attribution uses
        # includesQuality, includesRegion): read as object properties, and reported.
        self.undeclared = sorted({local(y) for _, o in g.subject_objects(OWL.hasKey)
                                  for y in Collection(g, o) if owned(y)}
                                 - set(self.oprops) - set(self.dprops))
        self.oprops = sorted(self.oprops + self.undeclared)
        self.ax = []   # list of tuples
        self.doc = {}  # name -> (label, comment)
        for kind in (self.classes, self.oprops, self.dprops):
            for n in kind:
                u = rdflib.URIRef(D0 + n[3:]) if n.startswith('d0_') else rdflib.URIRef(DUL + n)
                lab = [str(l) for l in g.objects(u, RDFS.label) if getattr(l, 'language', None) in (None, 'en')]
                com = [str(c) for c in g.objects(u, RDFS.comment)]
                self.doc[n] = (lab[0] if lab else n, com[0] if com else
                               ('Not declared in the source: used only in a HasKey axiom, read here as an object property.'
                                if n in self.undeclared else ''))
        self._axioms()

    def lst(self, x):
        return list(Collection(self.g, x))

    def pe(self, x):
        if isinstance(x, BNode):
            return ('inv', local(self.g.value(x, OWL.inverseOf)))
        return local(x)

    def ce(self, x):
        g = self.g
        if not isinstance(x, BNode):
            return ('name', local(x))
        if (x, OWL.unionOf, None) in g:
            return ('or', [self.ce(y) for y in self.lst(g.value(x, OWL.unionOf))])
        if (x, OWL.intersectionOf, None) in g:
            return ('and', [self.ce(y) for y in self.lst(g.value(x, OWL.intersectionOf))])
        p = g.value(x, OWL.onProperty)
        assert p is not None and not isinstance(p, BNode), x
        p = local(p)
        if g.value(x, OWL.someValuesFrom) is not None:
            return ('some', p, self.ce(g.value(x, OWL.someValuesFrom)))
        if g.value(x, OWL.allValuesFrom) is not None:
            return ('all', p, self.ce(g.value(x, OWL.allValuesFrom)))
        if g.value(x, OWL.hasSelf) is not None:
            return ('self', p)
        if g.value(x, OWL.cardinality) is not None:
            return ('card', int(g.value(x, OWL.cardinality)), p)
        if g.value(x, OWL.minQualifiedCardinality) is not None:
            return ('minq', int(g.value(x, OWL.minQualifiedCardinality)), p, self.ce(g.value(x, OWL.onClass)))
        raise ValueError(list(g.predicate_objects(x)))

    def _axioms(self):
        g, A = self.g, self.ax
        def named(x): return not isinstance(x, BNode)
        for s, o in sorted(g.subject_objects(RDFS.subClassOf), key=str):
            if not named(s):
                continue
            A.append(('sub', local(s), self.ce(o)))
        for s, o in sorted(g.subject_objects(OWL.equivalentClass), key=str):
            A.append(('equiv', local(s), self.ce(o)))
        for s, o in sorted(g.subject_objects(OWL.disjointWith), key=str):
            A.append(('disj', local(s), local(o)))
        dp = set(self.dprops)
        for s, o in sorted(g.subject_objects(RDFS.domain), key=str):
            A.append(('ddom' if local(s) in dp else 'dom', local(s), self.ce(o)))
        for s, o in sorted(g.subject_objects(RDFS.range), key=str):
            if local(s) in dp:
                A.append(('drng', local(s), local(o)))
            else:
                A.append(('rng', local(s), self.ce(o)))
        for s, o in sorted(g.subject_objects(RDFS.subPropertyOf), key=str):
            A.append(('dsubprop' if local(s) in dp else 'subprop', local(s), local(o)))
        # EquivalentObjectProperties(p q) is read as two sub-property axioms
        for s, o in sorted(g.subject_objects(OWL.equivalentProperty), key=str):
            assert local(s) not in dp and local(s) != local(o)
            A.append(('subprop', local(s), local(o)))
            A.append(('subprop', local(o), local(s)))
        seen = set()
        for s, o in sorted(g.subject_objects(OWL.inverseOf), key=str):
            if isinstance(s, BNode):
                continue
            k = frozenset((local(s), local(o)))
            if k in seen:
                continue
            seen.add(k)
            A.append(('inv', local(s), local(o)))
        for t, tag in [(OWL.TransitiveProperty, 'trans'), (OWL.SymmetricProperty, 'sym'),
                       (OWL.AsymmetricProperty, 'asym'), (OWL.ReflexiveProperty, 'refl'),
                       (OWL.FunctionalProperty, 'func'), (OWL.InverseFunctionalProperty, 'ifunc'),
                       (OWL.IrreflexiveProperty, 'irrefl')]:
            for p in sorted(g.subjects(RDF.type, t), key=str):
                A.append((tag, local(p)))
        for s, o in sorted(g.subject_objects(OWL.propertyChainAxiom), key=str):
            A.append(('chain', [self.pe(y) for y in self.lst(o)], local(s)))
        for s, o in sorted(g.subject_objects(OWL.hasKey), key=str):
            A.append(('key', local(s), [local(y) for y in self.lst(o)]))
        # deterministic order (blank-node ids are random)
        A.sort(key=lambda a: (a[0], repr(a)))
        # sanity: every non-annotation triple pattern is covered
        handled = {RDFS.subClassOf, OWL.equivalentClass, OWL.disjointWith, RDFS.domain, RDFS.range,
                   RDFS.subPropertyOf, OWL.equivalentProperty, OWL.inverseOf, OWL.propertyChainAxiom, OWL.hasKey}
        logical = {OWL.propertyDisjointWith, OWL.disjointUnionOf,
                   OWL.complementOf, OWL.oneOf, OWL.hasValue, OWL.members, OWL.sameAs, OWL.differentFrom}
        bad = [p for p in set(g.predicates()) if p in logical]
        assert not bad, bad


if __name__ == '__main__':
    import sys, collections
    ir = IR(sys.argv[1])
    print(len(ir.classes), len(ir.oprops), len(ir.dprops), ir.datatypes)
    print(collections.Counter(a[0] for a in ir.ax))
