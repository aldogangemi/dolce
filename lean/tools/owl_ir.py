"""A general OWL 2 (RDF/XML) reader into a small intermediate representation, used for the
DOLCE branches (basic, n-ary relations, epistemic) and for the DUL+d0 <-> DOLCE bridge.

Unlike ir.py (kept as is for DUL/d0), it covers every OWL construct used by the three
DOLCE files: complements, qualified min/max/exact cardinalities, disjoint unions,
AllDisjointClasses, functional / inverse-functional / irreflexive properties, inverse
property expressions inside restrictions, chains and sub-properties.

Class expressions (ce):
  ('name', C) | ('and', [ce]) | ('or', [ce]) | ('not', ce)
  | ('some', P, ce) | ('all', P, ce) | ('self', P)
  | ('min', n, P, ce) | ('max', n, P, ce) | ('exact', n, P, ce)      (ce = Thing if unqualified)
Property expressions P: a name, or ('inv', name).

Axioms:
  ('sub', ce, ce)  ('equiv', ce, ce)  ('disj', [C...])  ('dom', P, ce)  ('rng', P, ce)
  ('subprop', P, P)  ('inv', p, q)  ('trans'|'sym'|'asym'|'refl'|'irrefl'|'func'|'ifunc', p)
  ('chain', [P...], q)  ('key', C, [p...])
  ('ddom', p, ce) ('drng', p, dt) ('dsubprop', p, q) ('dfunc', p)

Names are made unique across sources by a prefix per namespace (PREFIX below); a Lean
generator strips the prefix again inside the matching Lean namespace.
"""
import rdflib
from rdflib import RDF, RDFS, OWL, BNode
from rdflib.collection import Collection

NS = {
    "http://www.ontologydesignpatterns.org/ont/dul/DUL.owl#": "",
    "http://www.ontologydesignpatterns.org/ont/d0.owl#": "d0_",
    "https://w3id.org/DOLCE/OWL/DOLCEbasic#": "db_",
    "https://w3id.org/DOLCE/OWL/DOLCEnaryRel#": "dn_",
    "https://w3id.org/DOLCE/OWL/DOLCEepistemic#": "de_",
}
THING = ('name', 'Thing')


def local(u):
    s = str(u)
    if s == str(OWL.Thing):
        return 'Thing'
    if s == str(OWL.Nothing):
        return 'Nothing'
    for ns, pre in NS.items():
        if s.startswith(ns):
            return pre + s[len(ns):]
    raise ValueError(f"unknown namespace: {s}")


def owned(u):
    return not isinstance(u, BNode) and any(str(u).startswith(ns) for ns in NS)


def strip(name):
    for pre in NS.values():
        if pre and name.startswith(pre):
            return name[len(pre):]
    return name


class OWLIR:
    def __init__(self, paths):
        g = rdflib.Graph()
        for p in paths:
            g.parse(p, format='turtle' if p.endswith('.ttl') else 'xml')
        self.g = g
        self.classes = sorted(local(c) for c in g.subjects(RDF.type, OWL.Class) if owned(c))
        self.oprops = sorted(local(p) for p in g.subjects(RDF.type, OWL.ObjectProperty) if owned(p))
        self.dprops = sorted(local(p) for p in g.subjects(RDF.type, OWL.DatatypeProperty) if owned(p))
        self.datatypes = sorted(str(d).split('#')[-1] for d in g.subjects(RDF.type, RDFS.Datatype))
        # properties used in a HasKey without a declaration: read as object properties
        self.undeclared = sorted({local(y) for _, o in g.subject_objects(OWL.hasKey)
                                  for y in Collection(g, o) if owned(y)} - set(self.oprops) - set(self.dprops))
        self.oprops = sorted(self.oprops + self.undeclared)
        self.doc = {}
        for u in set(g.subjects(RDF.type, OWL.Class)) | set(g.subjects(RDF.type, OWL.ObjectProperty)) \
                | set(g.subjects(RDF.type, OWL.DatatypeProperty)):
            if not owned(u):
                continue
            lab = [str(l) for l in g.objects(u, RDFS.label) if getattr(l, 'language', None) in (None, 'en')]
            com = [str(c) for c in g.objects(u, RDFS.comment)]
            self.doc[local(u)] = (lab[0] if lab else strip(local(u)), com[0] if com else '')
        self.ax = []
        self._axioms()

    def lst(self, x):
        return list(Collection(self.g, x))

    def pe(self, x):
        if isinstance(x, BNode):
            q = self.g.value(x, OWL.inverseOf)
            assert q is not None and not isinstance(q, BNode), list(self.g.predicate_objects(x))
            return ('inv', local(q))
        return local(x)

    def ce(self, x):
        g = self.g
        if not isinstance(x, BNode):
            return ('name', local(x))
        if (x, OWL.unionOf, None) in g:
            return ('or', [self.ce(y) for y in self.lst(g.value(x, OWL.unionOf))])
        if (x, OWL.intersectionOf, None) in g:
            return ('and', [self.ce(y) for y in self.lst(g.value(x, OWL.intersectionOf))])
        if (x, OWL.complementOf, None) in g:
            return ('not', self.ce(g.value(x, OWL.complementOf)))
        p = g.value(x, OWL.onProperty)
        assert p is not None, list(g.predicate_objects(x))
        p = self.pe(p)
        if g.value(x, OWL.someValuesFrom) is not None:
            return ('some', p, self.ce(g.value(x, OWL.someValuesFrom)))
        if g.value(x, OWL.allValuesFrom) is not None:
            return ('all', p, self.ce(g.value(x, OWL.allValuesFrom)))
        if g.value(x, OWL.hasSelf) is not None:
            return ('self', p)
        oc = g.value(x, OWL.onClass)
        filler = self.ce(oc) if oc is not None else THING
        for pred, tag in [(OWL.cardinality, 'exact'), (OWL.qualifiedCardinality, 'exact'),
                          (OWL.minCardinality, 'min'), (OWL.minQualifiedCardinality, 'min'),
                          (OWL.maxCardinality, 'max'), (OWL.maxQualifiedCardinality, 'max')]:
            v = g.value(x, pred)
            if v is not None:
                return (tag, int(v), p, filler)
        raise ValueError(list(g.predicate_objects(x)))

    def _axioms(self):
        g, A = self.g, self.ax
        dp = set(self.dprops)
        for s, o in g.subject_objects(RDFS.subClassOf):
            A.append(('sub', self.ce(s), self.ce(o)))
        for s, o in g.subject_objects(OWL.equivalentClass):
            A.append(('equiv', self.ce(s), self.ce(o)))
        for s, o in g.subject_objects(OWL.disjointWith):
            A.append(('disj', sorted([local(s), local(o)])))
        for s in g.subjects(RDF.type, OWL.AllDisjointClasses):
            A.append(('disj', sorted(local(y) for y in self.lst(g.value(s, OWL.members)))))
        for s, o in g.subject_objects(OWL.disjointUnionOf):
            parts = [local(y) for y in self.lst(o)]
            A.append(('equiv', ('name', local(s)), ('or', [('name', y) for y in parts])))
            A.append(('disj', sorted(parts)))
        for s, o in g.subject_objects(RDFS.domain):
            A.append(('ddom' if local(s) in dp else 'dom', local(s), self.ce(o)))
        for s, o in g.subject_objects(RDFS.range):
            if local(s) in dp:
                A.append(('drng', local(s), str(o).split('#')[-1]))
            else:
                A.append(('rng', local(s), self.ce(o)))
        for s, o in g.subject_objects(RDFS.subPropertyOf):
            if local(s) in dp:
                A.append(('dsubprop', local(s), local(o)))
            else:
                A.append(('subprop', self.pe(s), self.pe(o)))
        seen = set()
        for s, o in g.subject_objects(OWL.inverseOf):
            if isinstance(s, BNode):
                continue          # anonymous inverse property expression, handled by pe()
            k = frozenset((local(s), local(o)))
            if k in seen:
                continue
            seen.add(k)
            a, b = sorted(k) if len(k) == 2 else (local(s), local(s))
            A.append(('inv', a, b))
        for t, tag in [(OWL.TransitiveProperty, 'trans'), (OWL.SymmetricProperty, 'sym'),
                       (OWL.AsymmetricProperty, 'asym'), (OWL.ReflexiveProperty, 'refl'),
                       (OWL.IrreflexiveProperty, 'irrefl'), (OWL.FunctionalProperty, 'func'),
                       (OWL.InverseFunctionalProperty, 'ifunc')]:
            for p in g.subjects(RDF.type, t):
                if local(p) in dp:
                    assert tag == 'func'
                    A.append(('dfunc', local(p)))
                else:
                    A.append((tag, local(p)))
        for s, o in g.subject_objects(OWL.propertyChainAxiom):
            A.append(('chain', [self.pe(y) for y in self.lst(o)], local(s)))
        for s, o in g.subject_objects(OWL.hasKey):
            A.append(('key', local(s), [local(y) for y in self.lst(o)]))
        # deterministic order and no duplicates (blank-node ids are random)
        uniq = {repr(a): a for a in A}
        self.ax = A[:] = sorted(uniq.values(), key=lambda a: (a[0], repr(a)))
        handled = {RDFS.subClassOf, OWL.equivalentClass, OWL.disjointWith, RDFS.domain, RDFS.range,
                   RDFS.subPropertyOf, OWL.inverseOf, OWL.propertyChainAxiom, OWL.hasKey,
                   OWL.disjointUnionOf, OWL.members, OWL.complementOf}
        unhandled = {OWL.equivalentProperty, OWL.propertyDisjointWith, OWL.oneOf, OWL.hasValue,
                     OWL.sameAs, OWL.differentFrom, OWL.sourceIndividual, OWL.onProperties}
        bad = [p for p in set(g.predicates()) if p in unhandled]
        assert not bad, bad


def disp(name):
    """Display name: prefixed names as qualified names (db:Endurant), DUL names bare."""
    for pre in NS.values():
        if pre and name.startswith(pre):
            return pre[:-1] + ':' + name[len(pre):]
    return name


def owl(ce):
    """Compact DL-style rendering, for docstrings."""
    k = ce[0]
    if k == 'name': return disp(ce[1])
    if k == 'and': return '(' + ' ⊓ '.join(owl(c) for c in ce[1]) + ')'
    if k == 'or': return '(' + ' ⊔ '.join(owl(c) for c in ce[1]) + ')'
    if k == 'not': return '¬' + owl(ce[1])
    if k == 'some': return f"∃{pn(ce[1])}.{owl(ce[2])}"
    if k == 'all': return f"∀{pn(ce[1])}.{owl(ce[2])}"
    if k == 'self': return f"∃{pn(ce[1])}.Self"
    sym = {'min': '≥', 'max': '≤', 'exact': '='}[k]
    f = '' if ce[3] == THING else '.' + owl(ce[3])
    return f"({sym} {ce[1]} {pn(ce[2])}{f})"


def pn(p):
    return f"{disp(p[1])}⁻" if isinstance(p, tuple) else disp(p)


def owl_axiom(a):
    t = a[0]
    if t == 'sub': return f"{owl(a[1])} ⊑ {owl(a[2])}"
    if t == 'equiv': return f"{owl(a[1])} ≡ {owl(a[2])}"
    if t == 'disj': return 'Disjoint(' + ', '.join(disp(c) for c in a[1]) + ')'
    if t in ('dom', 'ddom'): return f"domain({disp(a[1])}) = {owl(a[2])}"
    if t == 'rng': return f"range({disp(a[1])}) = {owl(a[2])}"
    if t == 'drng': return f"range({disp(a[1])}) = xsd:{a[2]}"
    if t in ('subprop', 'dsubprop'): return f"{pn(a[1])} ⊑ {pn(a[2])}"
    if t == 'inv': return f"{disp(a[1])} ≡ {disp(a[2])}⁻"
    if t == 'chain': return ' ∘ '.join(pn(p) for p in a[1]) + f" ⊑ {disp(a[2])}"
    if t == 'key': return f"HasKey({disp(a[1])}, {', '.join(disp(p) for p in a[2])})"
    return {'trans': 'Transitive', 'sym': 'Symmetric', 'asym': 'Asymmetric', 'refl': 'Reflexive',
            'irrefl': 'Irreflexive', 'func': 'Functional', 'ifunc': 'InverseFunctional',
            'dfunc': 'Functional'}[t] + f"({disp(a[1])})"


if __name__ == '__main__':
    import sys, collections
    ir = OWLIR(sys.argv[1].split(','))
    print(len(ir.classes), 'classes', len(ir.oprops), 'oprops', len(ir.dprops), 'dprops')
    print(collections.Counter(a[0] for a in ir.ax))
    if len(sys.argv) > 2:
        for a in ir.ax:
            print(owl_axiom(a))
