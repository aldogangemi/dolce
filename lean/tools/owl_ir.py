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
  ('chain', [P...], q)  ('key', C, [p...])  ('pdisj', p, q)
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
CP = "http://www.ontologydesignpatterns.org/cp/owl/"
ODPONT = "http://www.ontologydesignpatterns.org/ont/"
FS = "https://w3id.org/framester/"
# Framester and the ontologies it imports. `...Old` marks the ontologydesignpatterns.org IRIs that
# Framester 1.9.3 declares equivalent to its w3id.org ones.
NS_FRAMESTER = {
    CP + "situation.owl#": "sit_", CP + "classification.owl#": "cla_", CP + "description.owl#": "des_",
    CP + "descriptionandsituation.owl#": "das_", CP + "participation.owl#": "par_",
    CP + "coparticipation.owl#": "cop_", CP + "specialization.owl#": "spe_", CP + "semiotics.owl#": "sem_",
    CP + "agentrole.owl#": "agr_",
    "http://www.w3.org/2004/02/skos/core#": "skos_",
    "http://www.w3.org/ns/lemon/ontolex#": "ontolex_", "http://www.lemon-model.net/lemon#": "lemon_",
    "http://babelnet.org/model/babelnet#": "bn_",
    FS + "schema/propbank/": "pb_", FS + "schema/": "fs_", FS + "framenet/tbox/": "fn_",
    FS + "vn/schema/": "vn_", FS + "prep/prepont/": "po_", FS + "wn/wn30/schema/": "wn_",
    FS + "wn/wn30/wordnet-verbnountropes/": "trope_",
    FS + "metanet/schema/": "mn_", FS + "ontos/": "ontos_",
    ODPONT + "framenet/tbox/": "fnOld_", ODPONT + "vn/vnschema31.owl#": "vnOld_",
    ODPONT + "po/prepont.owl#": "poOld_", ODPONT + "wn/wn30/schema/": "wnOld_",
    ODPONT + "own3/own2dul.owl#": "o2d_",
}
NS.update(NS_FRAMESTER)
# The Core Legal Ontology and its two extensions (github.com/aldogangemi/corelegalontology).
CLO = ODPONT + "clo/"
NS.update({CLO + "corelegal.owl#": "clo_", CLO + "normativepositions.owl#": "np_", CLO + "legalili.owl#": "lili_"})
NS[ODPONT + "epistemiccausal/EpistemicCausal.owl#"] = "ec_"
# ArCo Core (github.com/ICCD-MiBACT/ArCo), the OntoPiA ontologies it builds on, and the alignment in ../arco.
ARCO, ONTOPIA = "https://w3id.org/arco/ontology/", "https://w3id.org/italia/onto/"
NS.update({ARCO + "core/": "core_", ARCO + "natural-specimen-description/": "nsd_", ARCO + "denotative-description/": "dd_",
           ONTOPIA + "l0/": "l0_", ONTOPIA + "RO/": "ro_", ONTOPIA + "TI/": "ti_", ONTOPIA + "COV/": "cov_",
           "https://github.com/aldogangemi/dolce/arco/arco-core-dul.ttl#": "ad_",
           "http://dati.beniculturali.it/cis/": "cis_", "http://dati.gov.it/onto/dcatapit#": "dcatapit_",
           "http://xmlns.com/foaf/0.1/": "foaf_", "http://www.w3.org/2006/vcard/ns#": "vcard_"})
# RDF/OWL built-ins that Framester uses as ordinary classes and properties (outside OWL DL).
BUILTIN = {str(RDF.type): "rdf_type", str(OWL.Class): "owl_Class", str(RDF.List): "rdf_List"}
TOP = str(OWL.topObjectProperty)
THING = ('name', 'Thing')


def local(u):
    s = str(u)
    if s == str(OWL.Thing):
        return 'Thing'
    if s == str(OWL.Nothing):
        return 'Nothing'
    if s in BUILTIN:
        return BUILTIN[s]
    for ns, pre in NS.items():
        if s.startswith(ns):
            return pre + s[len(ns):].replace('-', '_')
    raise ValueError(f"unknown namespace: {s}")


def owned(u):
    return not isinstance(u, BNode) and (str(u) in BUILTIN or any(str(u).startswith(ns) for ns in NS))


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
        self._infer_undeclared()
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

    def _infer_undeclared(self):
        """Entities used in logical axioms without an owl:Class / owl:ObjectProperty declaration in
        these files, typed from the position they are used in (recorded in untyped_*)."""
        g = self.g
        annot = set(g.subjects(RDF.type, OWL.AnnotationProperty))
        cs, ps = set(), set()
        for p in (RDFS.subClassOf, OWL.equivalentClass, OWL.disjointWith):
            for s, o in g.subject_objects(p):
                cs |= {s, o}
        for p in (OWL.someValuesFrom, OWL.allValuesFrom, OWL.onClass):
            cs |= set(g.objects(None, p))
        for p in (OWL.unionOf, OWL.intersectionOf, OWL.members):
            for o in g.objects(None, p):
                cs |= set(Collection(g, o))
        for p in (RDFS.subPropertyOf, OWL.equivalentProperty, OWL.inverseOf):
            for s, o in g.subject_objects(p):
                if s not in annot:
                    ps |= {s, o}
        for p in (RDFS.domain, RDFS.range):
            for s, o in g.subject_objects(p):
                if s not in annot:
                    ps.add(s)
                    cs.add(o)
        ps |= set(g.objects(None, OWL.onProperty))
        for o in g.objects(None, OWL.propertyChainAxiom):
            ps |= set(Collection(g, o))
        known = set(self.classes) | set(self.oprops) | set(self.dprops)
        self.untyped_classes = sorted({local(c) for c in cs if owned(c)} - known)
        self.untyped_props = sorted({local(p) for p in ps if owned(p)} - known)
        self.classes = sorted(self.classes + self.untyped_classes)
        self.oprops = sorted(self.oprops + self.untyped_props)

    def dr(self, x):
        """Data range: ('dt', name) for a datatype, ('lits', [str]) for an enumeration of strings."""
        if isinstance(x, BNode):
            return ('lits', sorted(str(v) for v in self.lst(self.g.value(x, OWL.oneOf))))
        return ('dt', str(x).split('#')[-1])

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
        if p in self.dprops:
            for pred, tag in [(OWL.someValuesFrom, 'dsome'), (OWL.cardinality, 'dexact'),
                              (OWL.qualifiedCardinality, 'dexact'), (OWL.allValuesFrom, 'dall')]:
                v = g.value(x, pred)
                if v is not None:
                    if tag in ('dsome', 'dall'):
                        return (tag, p, self.dr(v))
                    assert int(v) == 1
                    dr = g.value(x, OWL.onDataRange)
                    return (tag, p, self.dr(dr) if dr is not None else ('dt', 'Literal'))
            raise ValueError(list(g.predicate_objects(x)))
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
        annot = set(g.subjects(RDF.type, OWL.AnnotationProperty))
        self.trivial_top = 0
        for s, o in g.subject_objects(RDFS.subPropertyOf):
            if s in annot:
                continue
            if str(o) == TOP:
                self.trivial_top += 1      # subPropertyOf owl:topObjectProperty says nothing
                continue
            if local(s) in dp:
                A.append(('dsubprop', local(s), local(o)))
            else:
                A.append(('subprop', self.pe(s), self.pe(o)))
        for s, o in g.subject_objects(OWL.equivalentProperty):
            A.append(('pequiv', self.pe(s), self.pe(o)))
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
        for s, o in g.subject_objects(OWL.propertyDisjointWith):
            A.append(('pdisj', *sorted((local(s), local(o)))))
        for s, o in g.subject_objects(OWL.propertyChainAxiom):
            A.append(('chain', [self.pe(y) for y in self.lst(o)], local(s)))
        for s, o in g.subject_objects(OWL.hasKey):
            A.append(('key', local(s), [local(y) for y in self.lst(o)]))
        # deterministic order and no duplicates (blank-node ids are random)
        uniq = {repr(a): a for a in A}
        self.ax = A[:] = sorted(uniq.values(), key=lambda a: (a[0], repr(a)))
        handled = {RDFS.subClassOf, OWL.equivalentClass, OWL.disjointWith, RDFS.domain, RDFS.range,
                   RDFS.subPropertyOf, OWL.inverseOf, OWL.propertyChainAxiom, OWL.hasKey,
                   OWL.disjointUnionOf, OWL.members, OWL.complementOf, OWL.propertyDisjointWith}
        unhandled = {OWL.hasValue,
                     OWL.sameAs, OWL.differentFrom, OWL.sourceIndividual, OWL.onProperties}
        bad = [p for p in set(g.predicates()) if p in unhandled]
        # sameAs between individuals is data, left out like every other assertion about individuals
        inds = set(g.subjects(RDF.type, OWL.NamedIndividual))
        if all(s in inds and o in inds for s, o in g.subject_objects(OWL.sameAs)):
            bad = [p for p in bad if p != OWL.sameAs]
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
    if k == 'dsome': return f"∃{disp(ce[1])}.{drn(ce[2])}"
    if k == 'dall': return f"∀{disp(ce[1])}.{drn(ce[2])}"
    if k == 'dexact': return f"(= 1 {disp(ce[1])}.{drn(ce[2])})"
    sym = {'min': '≥', 'max': '≤', 'exact': '='}[k]
    f = '' if ce[3] == THING else '.' + owl(ce[3])
    return f"({sym} {ce[1]} {pn(ce[2])}{f})"


def drn(d):
    if d[0] == 'lits':
        return '{' + ', '.join(f'"{v}"' for v in d[1]) + '}'
    return ('rdfs:' if d[1] == 'Literal' else 'xsd:') + d[1]


def pn(p):
    return f"{disp(p[1])}⁻" if isinstance(p, tuple) else disp(p)


def owl_axiom(a):
    t = a[0]
    if t == 'sub': return f"{owl(a[1])} ⊑ {owl(a[2])}"
    if t == 'equiv': return f"{owl(a[1])} ≡ {owl(a[2])}"
    if t == 'disj': return 'Disjoint(' + ', '.join(disp(c) for c in a[1]) + ')'
    if t in ('dom', 'ddom'): return f"domain({disp(a[1])}) = {owl(a[2])}"
    if t == 'rng': return f"range({disp(a[1])}) = {owl(a[2])}"
    if t == 'drng': return f"range({disp(a[1])}) = {drn(('dt', a[2]))}"
    if t in ('subprop', 'dsubprop'): return f"{pn(a[1])} ⊑ {pn(a[2])}"
    if t == 'pequiv': return f"{pn(a[1])} ≡ {pn(a[2])}"
    if t == 'inv': return f"{disp(a[1])} ≡ {disp(a[2])}⁻"
    if t == 'pdisj': return f"DisjointObjectProperties({disp(a[1])}, {disp(a[2])})"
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
